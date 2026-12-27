/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ParametricBorelExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The primitive of the flat perturbation used in the calendar counterexample. -/

open Filter Set MeasureTheory
open scoped ContDiff Topology Interval

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

/-- The right-hand flat profile is zero before activation. -/
noncomputable def flatCalendarProfile (h : ℝ) : ℝ :=
  expNegInvGlue ((max h 0)^2)

theorem flatCalendarProfile_pos {h : ℝ} (hh : 0 < h) : 0 < flatCalendarProfile h := by
  unfold flatCalendarProfile
  rw [max_eq_left hh.le]
  exact expNegInvGlue.pos_of_pos (by positivity)

theorem continuous_flatCalendarProfile : Continuous flatCalendarProfile :=
  (expNegInvGlue.contDiff (n := 1)).continuous.comp ((continuous_id.max continuous_const).pow 2)

private theorem hasDerivAt_flatCalendarProfile {h : ℝ} (hh : 0 < h) :
    HasDerivAt flatCalendarProfile (flatCalendarProfile h*(2/h^3)) h := by
  have he : flatCalendarProfile =ᶠ[𝓝 h] fun z => Real.exp (-(1/z^2)) := by
    filter_upwards [Ioi_mem_nhds hh] with z (hz : 0 < z)
    rw [flatCalendarProfile,max_eq_left hz.le,expNegInvGlue,ite_eq_right (not_le_of_gt (sq_pos_of_pos hz)),
      one_div]
  have hP : HasDerivAt (fun z : ℝ => z^2) (2*h) h := by
    convert (hasDerivAt_id h).pow 2 using 1
    · funext z
      rfl
    · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  have hN := ((hP.inv (pow_ne_zero _ hh.ne')).neg).exp
  refine (?_ : HasDerivAt (fun z => Real.exp (-(1/z^2))) (flatCalendarProfile h*(2/h^3)) h)
    |>.congr_of_eventuallyEq he
  rw [he.self_of_nhds]
  convert hN using 1
  · funext z
    change Real.exp (-(1/z^2)) = Real.exp (-(z^2)⁻¹)
    rw [one_div]
  · change Real.exp (-(1/h^2))*(2/h^3) =
      Real.exp (-(h^2)⁻¹)*(-(-(2*h)/(h^2)^2))
    rw [one_div]
    field_simp [hh.ne']

/-- The integral introducing the price difference in the flat-jet
example is asymptotic to `h³ * exp(-1/h²) / 2` from the right. -/
theorem tendsto_flatCalendarProfile_integral_ratio :
    Tendsto (fun h => (∫ t in (0:ℝ)..h, flatCalendarProfile t)/
      (h^3*flatCalendarProfile h/2)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let F := fun h : ℝ => ∫ t in (0:ℝ)..h, flatCalendarProfile t
  let G := fun h : ℝ => h^3*flatCalendarProfile h/2
  let K := fun h : ℝ => 1+(3:ℝ)/2*h^2
  have h₁ : ∀ᶠ h : ℝ in 𝓝[>] 0, HasDerivAt F (flatCalendarProfile h) h :=
    Eventually.of_forall fun h => (continuous_flatCalendarProfile.integral_hasStrictDerivAt 0 h).hasDerivAt
  have h₂ : ∀ᶠ h : ℝ in 𝓝[>] 0, HasDerivAt G (flatCalendarProfile h*K h) h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hCube : HasDerivAt (fun z : ℝ => z^3) (3*h^2) h := by
      convert (hasDerivAt_id h).pow 3 using 1
      · funext z
        rfl
      · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
    have he := (hCube.mul (hasDerivAt_flatCalendarProfile hh)).div_const 2
    convert he using 1
    dsimp only [K]
    field_simp [hh.ne']
    ring
  have hNZ : ∀ᶠ h : ℝ in 𝓝[>] 0, flatCalendarProfile h*K h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (mul_pos (flatCalendarProfile_pos hh) (by dsimp only [K]; positivity)).ne'
  have hNF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (continuous_flatCalendarProfile.integral_hasStrictDerivAt 0 0).hasDerivAt.continuousAt
    simpa only [intervalIntegral.integral_same,F] using h.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hNG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous G := ((continuous_id.pow 3).mul continuous_flatCalendarProfile).div_const 2
    simpa only [G,zero_pow (by norm_num : (3:ℕ) ≠ 0),zero_mul,zero_div] using
      h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hK : Tendsto K (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Continuous K := by dsimp only [K]; fun_prop
    simpa only [K,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hRatio : Tendsto (fun h => flatCalendarProfile h/(flatCalendarProfile h*K h))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    refine (show Tendsto (fun h => (K h)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) by
      simpa only [inv_one] using hK.inv₀ one_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [← one_div,mul_comm (flatCalendarProfile h)]
    simpa only [one_mul] using
      (mul_div_mul_right 1 (K h) (flatCalendarProfile_pos hh).ne').symm
  exact HasDerivAt.lhopital_zero_nhdsGT h₁ h₂ hNZ hNF hNG hRatio

private theorem flatCalendarProfile_eventuallyEq_smooth_product :
    flatCalendarProfile =ᶠ[𝓝 (0:ℝ)] fun h => expNegInvGlue h * expNegInvGlue (h^2/(1-h)) := by
  filter_upwards [Iio_mem_nhds (show (0:ℝ) < (1:ℝ)/2 by norm_num)] with h (hh : h < 1/2)
  by_cases hp : 0 < h
  · have hpos : 0 < h^2/(1-h) := div_pos (sq_pos_of_pos hp) (by linarith)
    rw [flatCalendarProfile,max_eq_left hp.le,expNegInvGlue,expNegInvGlue,expNegInvGlue,
      ite_eq_right (not_le_of_gt (sq_pos_of_pos hp)),ite_eq_right (not_le_of_gt hp),
      ite_eq_right (not_le_of_gt hpos),← Real.exp_add]
    congr 1
    field_simp [hp.ne',show 1-h ≠ 0 by linarith]
    ring
  · simp [flatCalendarProfile,max_eq_right (le_of_not_gt hp),expNegInvGlue.zero_of_nonpos (le_of_not_gt hp)]

private theorem flatCalendar_smooth_right_factor (k : ℕ∞ω) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (fun h => expNegInvGlue (h^2/(1-h))) 0 := by
  have hInner : ContDiffAt ℝ k (fun h : ℝ => h^2/(1-h)) 0 := by
    apply ContDiffAt.div
    · exact (contDiff_id.pow 2).contDiffAt
    · exact (contDiff_const.sub contDiff_id).contDiffAt
    · norm_num
  exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).of_le hk |>.contDiffAt.comp 0 hInner

/-- The exact calendar profile of the flat-price example is smooth
through the activation date. -/
theorem contDiff_flatCalendarProfile : ContDiff ℝ ∞ flatCalendarProfile := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).contDiffAt.mul
      (flatCalendar_smooth_right_factor ∞ le_rfl)).congr_of_eventuallyEq
        flatCalendarProfile_eventuallyEq_smooth_product
  · obtain h | h := lt_or_gt_of_ne hx
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      change flatCalendarProfile y = 0
      simp [flatCalendarProfile,max_eq_right (show y ≤ 0 from hy.le)]
    · have hE : flatCalendarProfile =ᶠ[𝓝 x] fun y => expNegInvGlue (y^2) := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        rw [flatCalendarProfile,max_eq_left (show 0 ≤ y from hy.le)]
      exact ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.pow 2)).contDiffAt.congr_of_eventuallyEq hE

/-- All time derivatives of the exact exponential flat profile vanish
at the activation date. -/
theorem iteratedDeriv_flatCalendarProfile_zero (k : ℕ) :
    iteratedDeriv k flatCalendarProfile 0 = 0 := by
  rw [flatCalendarProfile_eventuallyEq_smooth_product.iteratedDeriv_eq k,
    iteratedDeriv_fun_mul ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffAt
      (flatCalendar_smooth_right_factor _ (by simp))]
  exact Finset.sum_eq_zero (fun i _ => by rw [DufetelleMath.Analysis.iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos i 0 le_rfl,mul_zero,zero_mul])

/-- If a weighted flux is asymptotic to a constant times the flat
profile, its primitive is asymptotic with the same constant and the
explicit calendar normalization. -/
theorem tendsto_flatCalendarFlux_integral_ratio (flux : ℝ → ℝ) (c : ℝ)
    {b : ℝ} (hb : 0 < b) (hI : ∀ h ∈ Icc 0 b, IntervalIntegrable flux volume 0 h)
    (hRatio : Tendsto (fun h => flux h / flatCalendarProfile h)
      (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun h => (∫ t in (0:ℝ)..h, flux t) /
      (h^3*flatCalendarProfile h/2)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  let P := fun h => ∫ t in (0:ℝ)..h, flatCalendarProfile t
  let F := fun h => ∫ t in (0:ℝ)..h, flux t
  have hPos (h : ℝ) (hh : 0 < h) : 0 < P h :=
    intervalIntegral.integral_pos hh continuous_flatCalendarProfile.continuousOn
      (fun t ht => (flatCalendarProfile_pos ht.1).le)
      ⟨h,⟨hh.le,le_rfl⟩,flatCalendarProfile_pos hh⟩
  have hMain : Tendsto (fun h => F h / P h) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hNear := Metric.tendsto_nhds.mp hRatio (ε/2) (half_pos hε)
    obtain ⟨δ,hδ,hU⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hNear
    apply Filter.mem_of_superset ((nhdsGT_basis (0:ℝ)).mem_of_mem (lt_min hb hδ))
    intro h hh
    have hb' : h ≤ b := (hh.2.trans_le (min_le_left _ _)).le
    have hδ' : h < δ := hh.2.trans_le (min_le_right _ _)
    have hf := hI h ⟨hh.1.le,hb'⟩
    have hp := continuous_flatCalendarProfile.intervalIntegrable (μ := volume) 0 h
    have hBracket (u : ℝ) (hu : u ∈ Ioo 0 h) :
        (c-ε/2)*flatCalendarProfile u ≤ flux u ∧ flux u ≤ (c+ε/2)*flatCalendarProfile u := by
      have hs := hU (show u ∈ Ioo 0 δ from ⟨hu.1,hu.2.trans hδ'⟩)
      change dist (flux u / flatCalendarProfile u) c < ε/2 at hs
      rw [Real.dist_eq,abs_lt] at hs
      have hpu := flatCalendarProfile_pos hu.1
      exact ⟨(le_div_iff₀ hpu).mp (by linarith only [hs.1]),
        (div_le_iff₀ hpu).mp (by linarith only [hs.2])⟩
    have hLo : (c-ε/2)*P h ≤ F h := by
      dsimp only [P,F]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hh.1.le (hp.const_mul _) hf
        (fun u hu => (hBracket u hu).1)
    have hHi : F h ≤ (c+ε/2)*P h := by
      dsimp only [P,F]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hh.1.le hf (hp.const_mul _)
        (fun u hu => (hBracket u hu).2)
    have hC₁ := (le_div_iff₀ (hPos _ hh.1)).2 hLo
    have hC₂ := (div_le_iff₀ (hPos _ hh.1)).2 hHi
    change dist (F h / P h) c < ε
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hε,hC₁],by linarith only [hε,hC₂]⟩
  have hProduct := hMain.mul tendsto_flatCalendarProfile_integral_ratio
  rw [mul_one] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  change F h / P h * (P h/(h^3*flatCalendarProfile h/2)) = _
  rw [div_mul_div_comm,mul_comm (P h),mul_div_mul_right _ _ (hPos _ hh).ne']

/-- A positive first-order flux coefficient at the flat scale forces
strictly different integrated prices at every sufficiently small
positive horizon. -/
theorem eventually_flatCalendarFlux_integral_pos (flux : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    {b : ℝ} (hb : 0 < b) (hI : ∀ h ∈ Icc 0 b, IntervalIntegrable flux volume 0 h)
    (hRatio : Tendsto (fun h => flux h / flatCalendarProfile h)
      (𝓝[>] (0:ℝ)) (𝓝 c)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < ∫ t in (0:ℝ)..h, flux t := by
  have h := (tendsto_flatCalendarFlux_integral_ratio flux c hb hI hRatio).eventually
    (Ioi_mem_nhds hc)
  filter_upwards [h,self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  exact (div_pos_iff_of_pos_right (by positivity [flatCalendarProfile_pos ht'])).mp ht

end DufetelleMath.MathematicalFinance
