import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

/-! Convex strike interpolation using two certified price nodes on each side. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A uniform cap on the target's second derivative makes the
quadratically adjusted target concave on the strike interval. -/
theorem concaveOn_basketStrike_adjusted {target : ℝ → ℝ} {a b B : ℝ}
    (hd : Differentiable ℝ target) (hd' : Differentiable ℝ (deriv target))
    (hCurvature : ∀ x ∈ Icc a b, deriv (deriv target) x ≤ B) :
    ConcaveOn ℝ (Icc a b) (fun x => target x-B/2*x^2) := by
  have hFirst (x : ℝ) : HasDerivAt (fun z => target z-B/2*z^2)
      (deriv target x-B*x) x := by
    have hId : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
    convert (hd x).hasDerivAt.sub ((hId.pow 2).const_mul (B/2)) using 1
    norm_num
    ring
  have hSecond (x : ℝ) : HasDerivAt (fun z => deriv target z-B*z)
      (deriv (deriv target) x-B) x := by
    have hId : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
    convert (hd' x).hasDerivAt.sub (hId.const_mul B) using 1
    simp
  have hFun : deriv (fun z => target z-B/2*z^2) = fun z => deriv target z-B*z :=
    funext fun z => (hFirst z).deriv
  apply concaveOn_of_deriv2_nonpos' (convex_Icc a b)
  · exact fun x _ => (hFirst x).differentiableAt.differentiableWithinAt
  · rw [hFun]
    exact fun x _ => (hSecond x).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv (fun z => target z-B/2*z^2)) x ≤ 0
    rw [hFun,(hSecond x).deriv]
    exact sub_nonpos.mpr (hCurvature x hx)

/-- The pointwise strike estimate (48.9) after selecting one price
comparison point per basket. Its lower bound uses the nearer side. -/
theorem abs_basketStrike_error_le
    {candidate target : ℝ → ℝ} {a b c d x B E floor width : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hX : x ∈ Icc b c)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hFloor : 0 < floor)
    (hAB : b-a ∈ Icc floor width) (hBC : c-b ≤ width) (hCD : d-c ∈ Icc floor width)
    (hCandidate : ConvexOn ℝ (Icc a d) candidate)
    (hTarget : ConcaveOn ℝ (Icc a d) (fun z => target z-B/2*z^2))
    (ha : |candidate a-target a| ≤ E) (hb : |candidate b-target b| ≤ E)
    (hc : |candidate c-target c| ≤ E) (hd : |candidate d-target d| ≤ E) :
    |candidate x-target x| ≤ E*(1+width/floor)+3*B*width^2/8 := by
  let gap := fun z => candidate z-target z
  let g := fun z => gap z+B/2*z^2
  have hConv : ConvexOn ℝ (Icc a d) g := by
    convert hCandidate.add hTarget.neg using 1
    ext z
    dsimp only [g,gap,Pi.add_apply,Pi.neg_apply]
    ring
  have hWidth : 0 < width := hFloor.trans_le (hAB.1.trans hAB.2)
  have hExtra : E ≤ E*(1+width/floor)+3*B*width^2/8 := by
    have hTerm := mul_nonneg hE (div_nonneg hWidth.le hFloor.le)
    have hCurve : 0 ≤ 3*B*width^2/8 := by positivity
    nlinarith only [hTerm,hCurve]
  rcases eq_or_lt_of_le hX.1 with he | hbx
  · exact he ▸ hb.trans hExtra
  rcases eq_or_lt_of_le hX.2 with he | hxc
  · exact he.symm ▸ hc.trans hExtra
  have hA : a ∈ Icc a d := ⟨le_rfl,(hab.trans (hbc.trans hcd)).le⟩
  have hD : d ∈ Icc a d := ⟨hA.2,le_rfl⟩
  have hBm : b ∈ Icc a d := ⟨hab.le,(hbc.trans hcd).le⟩
  have hCm : c ∈ Icc a d := ⟨(hab.trans hbc).le,hcd.le⟩
  have hXm : x ∈ Icc a d := ⟨hab.le.trans hbx.le,hxc.le.trans hcd.le⟩
  have hGapA := abs_le.mp ha
  have hGapB := abs_le.mp hb
  have hGapC := abs_le.mp hc
  have hGapD := abs_le.mp hd
  change -E ≤ gap a ∧ gap a ≤ E at hGapA
  change -E ≤ gap b ∧ gap b ≤ E at hGapB
  change -E ≤ gap c ∧ gap c ≤ E at hGapC
  change -E ≤ gap d ∧ gap d ≤ E at hGapD
  have hE₂ : 0 ≤ 2*E/floor := by positivity
  have hUpper : gap x ≤ E+B*width^2/8 := by
    have hChord := hConv.secant_mono_aux1 hBm hCm hbx hxc
    change (c-b)*(gap x+B/2*x^2) ≤ (c-x)*(gap b+B/2*b^2)+(x-b)*(gap c+B/2*c^2) at hChord
    have hComb : (c-b)*gap x ≤ (c-b)*(E+B/2*(x-b)*(c-x)) := by
      nlinarith only [hChord,mul_le_mul_of_nonneg_left hGapB.2 (sub_nonneg.mpr hxc.le),
        mul_le_mul_of_nonneg_left hGapC.2 (sub_nonneg.mpr hbx.le)]
    have hPair : (x-b)*(c-x) ≤ width^2/4 := by
      nlinarith only [sq_nonneg ((x-b)-(c-x)),pow_le_pow_left₀ (sub_nonneg.mpr hbc.le) hBC 2]
    have hNet := le_of_mul_le_mul_left hComb (sub_pos.mpr hbc)
    nlinarith only [hNet,mul_le_mul_of_nonneg_left hPair (show 0 ≤ B/2 by positivity)]
  have hLowerNear {l span : ℝ} (hl : 0 ≤ l) (hl' : l ≤ width/2) (hSpan₀ : 0 ≤ span) (hSpan : span ≤ width) :
      E+(2*E/floor)*l+B/2*l*(span+l) ≤ E*(1+width/floor)+3*B*width^2/8 := by
    have hL := mul_le_mul_of_nonneg_left hl' hE₂
    have hP := mul_le_mul hl' (show span+l ≤ 3*width/2 by linarith only [hl',hSpan])
      (add_nonneg hSpan₀ hl) (by positivity)
    calc
      _ = E+(2*E/floor)*l+(B/2)*(l*(span+l)) := by ring
      _ ≤ E+(2*E/floor)*(width/2)+(B/2)*(width/2*(3*width/2)) :=
        add_le_add (add_le_add_right hL _) (mul_le_mul_of_nonneg_left hP (by positivity))
      _ = _ := by ring
  apply abs_le.mpr
  constructor
  · change -(E*(1+width/floor)+3*B*width^2/8) ≤ gap x
    by_cases hSide : x-b ≤ c-x
    · have hSlope := hConv.slope_mono_adjacent hA hXm hab hbx
      have hCross := (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbx)).mp hSlope
      change (g b-g a)*(x-b) ≤ (g x-g b)*(b-a) at hCross
      dsimp only [g] at hCross
      have hSlopeBound : -(2*E/floor)*(b-a) ≤ gap b-gap a := by
        have he : (2*E/floor)*floor = 2*E := div_mul_cancel₀ _ hFloor.ne'
        nlinarith only [he,mul_le_mul_of_nonneg_left hAB.1 hE₂,hGapB.1,hGapA.2]
      have hP := mul_le_mul_of_nonneg_right hSlopeBound (sub_nonneg.mpr hbx.le)
      have hBase := mul_le_mul_of_nonneg_right hGapB.1 (sub_nonneg.mpr hab.le)
      have hFinal : (b-a)*(-(E+(2*E/floor)*(x-b)+B/2*(x-b)*((b-a)+(x-b)))) ≤
          (b-a)*gap x := by
        nlinarith only [hCross,hP,hBase]
      have hRelax := hLowerNear (sub_nonneg.mpr hbx.le) (by linarith only [hSide,hBC]) (sub_nonneg.mpr hab.le) hAB.2
      exact (neg_le_neg hRelax).trans (le_of_mul_le_mul_left hFinal (sub_pos.mpr hab))
    · have hSlope := hConv.slope_mono_adjacent hXm hD hxc hcd
      have hCross := (div_le_div_iff₀ (sub_pos.mpr hxc) (sub_pos.mpr hcd)).mp hSlope
      change (g c-g x)*(d-c) ≤ (g d-g c)*(c-x) at hCross
      dsimp only [g] at hCross
      have hSlopeBound : gap d-gap c ≤ (2*E/floor)*(d-c) := by
        have he : (2*E/floor)*floor = 2*E := div_mul_cancel₀ _ hFloor.ne'
        nlinarith only [he,mul_le_mul_of_nonneg_left hCD.1 hE₂,hGapD.2,hGapC.1]
      have hP := mul_le_mul_of_nonneg_right hSlopeBound (sub_nonneg.mpr hxc.le)
      have hBase := mul_le_mul_of_nonneg_right hGapC.1 (sub_nonneg.mpr hcd.le)
      have hFinal : (d-c)*(-(E+(2*E/floor)*(c-x)+B/2*(c-x)*((d-c)+(c-x)))) ≤
          (d-c)*gap x := by
        nlinarith only [hCross,hP,hBase]
      have hRelax := hLowerNear (sub_nonneg.mpr hxc.le)
        (by linarith only [lt_of_not_ge hSide,hBC]) (sub_nonneg.mpr hcd.le) hCD.2
      exact (neg_le_neg hRelax).trans (le_of_mul_le_mul_left hFinal (sub_pos.mpr hcd))
  · change gap x ≤ _
    exact hUpper.trans (by
      have hTerm := mul_nonneg hE (div_nonneg hWidth.le hFloor.le)
      nlinarith only [hTerm,mul_nonneg hB (sq_nonneg width)])

/-- A basket with nonnegative weight gives a selected price point inside
its support interval. The conversion factor is bounded by the highest
strike of the support. -/
theorem exists_basketStrike_price_error_le
    {μ : Measure ℝ} {densityError weight strike priceError : ℝ → ℝ}
    {a b displacement upper : ℝ} (hab : a ≤ b)
    (hC : ContinuousOn densityError (Icc a b))
    (hW : IntervalIntegrable weight μ a b)
    (hW₀ : ∀ s ∈ Ioc a b, 0 ≤ weight s)
    (hMass : 0 < ∫ s in a..b, weight s ∂μ)
    (hStrike : ∀ s ∈ Icc a b, strike s ∈ Icc displacement upper)
    (hPrice : ∀ s ∈ Icc a b, priceError s = (strike s-displacement)/2*densityError s) :
    ∃ s ∈ Icc a b, |priceError s| ≤ (upper-displacement)*
      |∫ z in a..b, densityError z*weight z ∂μ|/(2*(∫ z in a..b, weight z ∂μ)) := by
  obtain ⟨s,hs,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (by simpa only [uIcc_of_le hab] using hC) hW
    (by simpa only [uIoc_of_le hab] using hW₀)
  rw [uIcc_of_le hab] at hs
  refine ⟨s,hs,?_⟩
  rw [hPrice s hs,abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hStrike s hs).1) (by norm_num)),
    he,abs_mul,abs_of_pos hMass]
  have hUpper := div_le_div_of_nonneg_right (sub_le_sub_right (hStrike s hs).2 displacement)
    (show 0 ≤ (2:ℝ) by norm_num)
  refine (mul_le_mul_of_nonneg_right hUpper (abs_nonneg _)).trans_eq ?_
  field_simp [hMass.ne']

end DufetelleMath.MathematicalFinance
