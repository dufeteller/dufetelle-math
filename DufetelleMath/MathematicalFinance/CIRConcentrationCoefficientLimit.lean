/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConcentrationScaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic

/-! Stability of the tested diagonal term under local coefficient freezing. -/

open MeasureTheory Set Filter
open scoped Topology

namespace DufetelleMath.MathematicalFinance

/-- Coefficients continuous at the centre of a parabolic strip converge
uniformly to their centre value on bounded rescaled coordinates. -/
theorem eventually_cirConcentration_parabolicCoefficient_close
    {F : ℝ × ℝ → ℝ} {t₀ x₀ : ℝ} (hF : ContinuousAt F (t₀,x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ s : ℝ, |s| ≤ 1 → ∀ r : ℝ, |r| ≤ 1 →
      |F (t₀+ℓ^2*s,x₀+ℓ*r)-F (t₀,x₀)| < ε := by
  obtain ⟨δ,hδ,hLocal⟩ := Metric.continuousAt_iff.mp hF ε hε
  have hNear : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, |ℓ| < min 1 δ := by
    have hBall : ∀ᶠ ℓ : ℝ in 𝓝 0, ℓ ∈ Metric.ball 0 (min 1 δ) :=
      Metric.ball_mem_nhds _ (lt_min zero_lt_one hδ)
    exact nhdsWithin_le_nhds (hBall.mono fun ℓ hℓ => by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hℓ)
  filter_upwards [hNear] with ℓ hℓ s hs r hr
  change dist (F (t₀+ℓ^2*s,x₀+ℓ*r)) (F (t₀,x₀)) < ε
  apply hLocal
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,add_sub_cancel_left,add_sub_cancel_left,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ℓ)]
  have hOne := hℓ.trans_le (min_le_left _ _)
  have hRadius := hℓ.trans_le (min_le_right _ _)
  have hLt : ℓ^2 ≤ |ℓ| := by
    have h := mul_le_mul_of_nonneg_left hOne.le (abs_nonneg ℓ)
    rwa [mul_one,← pow_two,sq_abs] at h
  exact ⟨((mul_le_of_le_one_right (sq_nonneg ℓ) hs).trans hLt).trans_lt hRadius,
    (mul_le_of_le_one_right (abs_nonneg ℓ) hr).trans_lt hRadius⟩

/-- Testing on a finite rescaled price strip is continuous with respect to
uniform convergence. The estimates allow a parameter indexing every time
inside the plateau. -/
theorem eventually_integral_close_of_uniform_price_strip {ι T : Type*} {l : Filter ι} {S : Set T}
    {a b : ℝ} (hab : a ≤ b) {F : ι → T → ℝ → ℝ} {L : ℝ → ℝ}
    (hL : IntervalIntegrable L volume a b)
    (hF : ∀ᶠ i in l, ∀ t ∈ S, IntervalIntegrable (F i t) volume a b)
    (hUniform : ∀ δ > 0, ∀ᶠ i in l, ∀ t ∈ S, ∀ x ∈ Icc a b, |F i t x-L x| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ S, |(∫ x in a..b, F i t x) - ∫ x in a..b, L x| < ε := by
  let δ := ε/(b-a+1)
  have hLen : 0 ≤ b-a := sub_nonneg.mpr hab
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [hF,hUniform δ hδ] with i hi hu t ht
  rw [← intervalIntegral.integral_sub (hi t ht) hL]
  have hAbs : IntervalIntegrable (fun x => |F i t x-L x|) volume a b := (hi t ht).sub hL |>.abs
  have hInt := intervalIntegral.integral_mono_on hab hAbs (intervalIntegrable_const (c := δ)) (hu t ht)
  have hLeft := intervalIntegral.abs_integral_le_integral_abs (f := F i t-L) (μ := volume) hab
  rw [intervalIntegral.integral_const,smul_eq_mul] at hInt
  refine (hLeft.trans hInt).trans_lt ?_
  have hMul : (b-a)*δ < (b-a+1)*δ := mul_lt_mul_of_pos_right (by linarith) hδ
  convert hMul using 1
  dsimp only [δ]
  field_simp

/-- A nonzero limit of the width-scaled test pairing gives an inverse-width
lower bound on the unscaled pairing, uniformly over the time plateau. -/
theorem eventually_cirConcentration_pairing_ge_of_uniform_limit {T : Type*} {S : Set T}
    {P : ℝ → T → ℝ} {limit : ℝ} (hLimit : limit ≠ 0)
    (hClose : ∀ ε > 0, ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, |ℓ*P ℓ t-limit| < ε) :
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, (|limit|/2)/ℓ ≤ |P ℓ t| := by
  have hε : 0 < |limit|/2 := div_pos (abs_pos.mpr hLimit) zero_lt_two
  have hPos : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
  filter_upwards [hPos,hClose (|limit|/2) hε] with ℓ hℓ h t ht
  have hTriangle : |limit| ≤ |ℓ*P ℓ t| + |ℓ*P ℓ t-limit| := by
    simpa only [abs_sub_comm limit (ℓ*P ℓ t),add_comm,sub_zero] using abs_sub_le limit (ℓ*P ℓ t) 0
  apply (div_le_iff₀ hℓ).mpr
  rw [abs_mul,abs_of_pos hℓ] at hTriangle
  linarith only [hTriangle,h t ht,mul_comm ℓ (|P ℓ t|)]

private theorem abs_rescaledDiagonalQuotient_sub_le {a a₀ q q₀ δ : ℝ}
    (hδ : 0 < δ) (hq : δ ≤ q) (hq₀ : δ ≤ q₀) :
    |a/q-a₀/q₀| ≤ |a-a₀|/δ+|a₀| *|q-q₀|/δ^2 := by
  have hqP := hδ.trans_le hq
  have hq₀P := hδ.trans_le hq₀
  have he : a/q-a₀/q₀ = (a-a₀)/q+a₀*(q₀-q)/(q*q₀) := by field_simp; ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_of_pos hqP,abs_div,abs_mul,abs_of_pos (mul_pos hqP hq₀P),abs_sub_comm q₀ q]
  refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hδ hq) ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_pos_of_pos hδ)
    (by simpa only [pow_two] using mul_le_mul hq hq₀ hδ.le hqP.le)

/-- The diagonal coefficient after rescaling is `a ψ² / (q + B ψ)`.
The tested price integral tends uniformly on the time plateau to the one
with `a` and `q` evaluated at the centre. The smallness condition keeps the
perturbed tilted density positive throughout the concentration strip. -/
theorem eventually_cirConcentration_diagonalCoefficientIntegral_close
    (a q : ℝ × ℝ → ℝ) (ψ w : ℝ → ℝ) (t₀ x₀ B P W : ℝ)
    (ha : Continuous a) (hq : Continuous q) (hψ : Continuous ψ) (hw : Continuous w)
    (hq₀ : 0 < q (t₀,x₀)) (hW : 0 ≤ W)
    (hψBound : ∀ x ∈ Icc (-1:ℝ) 1, |ψ x| ≤ P ∧ |B*ψ x| ≤ q (t₀,x₀)/4)
    (hwBound : ∀ x ∈ Icc (-1:ℝ) 1, |w x| ≤ W)
    {ε : ℝ} (hε : 0 < ε) :
    let L := fun x => a (t₀,x₀)/(q (t₀,x₀)+B*ψ x)*(ψ x)^2*w x
    let F := fun ℓ t x =>
      a (t₀+ℓ^2*t,x₀+ℓ*x)/(q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x)*(ψ x)^2*w x
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-1:ℝ) 1, |(∫ x in (-1:ℝ)..1, F ℓ t x) - ∫ x in (-1:ℝ)..1, L x| < ε := by
  intro L F
  let S := Icc (-1:ℝ) 1
  let q₀ := q (t₀,x₀)
  let a₀ := a (t₀,x₀)
  let floor := q₀/2
  have hf : 0 < floor := half_pos hq₀
  have ht (x : ℝ) (hx : x ∈ S) : |x| ≤ 1 := abs_le.mpr hx
  have hBase (x : ℝ) (hx : x ∈ S) : floor ≤ q₀+B*ψ x := by
    have hb := (abs_le.mp (hψBound x hx).2).1
    change -(q₀/4) ≤ B*ψ x at hb
    dsimp only [floor]
    linarith only [hb,hq₀]
  have hFloor : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t x : ℝ, t ∈ S → x ∈ S →
      floor ≤ q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x := by
    filter_upwards [eventually_cirConcentration_parabolicCoefficient_close (t₀ := t₀) (x₀ := x₀) hq.continuousAt
      (show 0 < q₀/4 by positivity)] with ℓ hl t x ht' hx'
    have hb := (abs_le.mp (hψBound x hx').2).1
    have hq' := (abs_lt.mp (hl t (ht t ht') x (ht x hx'))).1
    change -(q₀/4) ≤ B*ψ x at hb
    change -(q₀/4) < q (t₀+ℓ^2*t,x₀+ℓ*x)-q₀ at hq'
    dsimp only [floor]
    linarith only [hb,hq']
  have hIntL : IntervalIntegrable L volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have hDen : ContinuousOn (fun x => q₀+B*ψ x) S := by fun_prop
    exact (((continuousOn_const.div hDen (fun x hx => (hf.trans_le (hBase x hx)).ne')).mul
      (hψ.continuousOn.pow 2)).mul hw.continuousOn)
  have hIntF : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, IntervalIntegrable (F ℓ t) volume (-1) 1 := by
    filter_upwards [hFloor] with ℓ hflo t ht'
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have hA : ContinuousOn (fun x => a (t₀+ℓ^2*t,x₀+ℓ*x)) S := by fun_prop
    have hDen : ContinuousOn (fun x => q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x) S := by fun_prop
    exact (((hA.div hDen (fun x hx => (hf.trans_le (hflo t x ht' hx)).ne')).mul
      (hψ.continuousOn.pow 2)).mul hw.continuousOn)
  refine eventually_integral_close_of_uniform_price_strip (S := S) (by norm_num) hIntL hIntF ?_ hε
  intro e he
  let C := 1/floor+|a₀|/floor^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let δ := e/(1+C*P^2*W)
  have hDen : 0 < 1+C*P^2*W := by positivity
  have hδ : 0 < δ := div_pos he hDen
  filter_upwards [hFloor,eventually_cirConcentration_parabolicCoefficient_close (t₀ := t₀) (x₀ := x₀) ha.continuousAt hδ,
    eventually_cirConcentration_parabolicCoefficient_close (t₀ := t₀) (x₀ := x₀) hq.continuousAt hδ] with ℓ hflo ha' hq' t ht' x hx'
  have hQuot := abs_rescaledDiagonalQuotient_sub_le hf (hflo t x ht' hx') (hBase x hx') (a := a (t₀+ℓ^2*t,x₀+ℓ*x)) (a₀ := a₀)
  have hAδ := (ha' t (ht t ht') x (ht x hx')).le
  have hQδ := (hq' t (ht t ht') x (ht x hx')).le
  have hQEq : q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x-(q₀+B*ψ x) = q (t₀+ℓ^2*t,x₀+ℓ*x)-q₀ := by ring
  rw [hQEq] at hQuot
  have hQ : |a (t₀+ℓ^2*t,x₀+ℓ*x)/(q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x)-a₀/(q₀+B*ψ x)| ≤ δ*C := by
    refine hQuot.trans ?_
    have h := add_le_add (div_le_div_of_nonneg_right hAδ hf.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQδ (abs_nonneg a₀)) (sq_nonneg floor))
    exact h.trans_eq (by dsimp only [C]; ring)
  have hP2 : (ψ x)^2 ≤ P^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ψ x)) (hψBound x hx').1 2
  have hBias : δ*C*P^2*W ≤ e := by
    have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) :
      C*P^2*W ≤ 1+C*P^2*W) hδ.le
    rw [show δ*(1+C*P^2*W) = e from div_mul_cancel₀ _ hDen.ne'] at hh
    convert hh using 1
    ring
  change |a (t₀+ℓ^2*t,x₀+ℓ*x)/(q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x)*(ψ x)^2*w x-
    a₀/(q₀+B*ψ x)*(ψ x)^2*w x| ≤ e
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (ψ x))]
  exact (mul_le_mul (mul_le_mul hQ hP2 (sq_nonneg _) (mul_nonneg hδ.le hC)) (hwBound x hx')
    (abs_nonneg _) (by positivity)).trans hBias

/-- Uniformly bounded lower-order pairings cannot cancel the inverse-width
diagonal contribution. -/
theorem eventually_cirConcentration_wholePairing_ge {T : Type*} {S : Set T}
    {P R : ℝ → T → ℝ} {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hLead : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, C/ℓ ≤ |P ℓ t|)
    (hRest : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, |R ℓ t| ≤ M) :
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, (C/2)/ℓ ≤ |P ℓ t+R ℓ t| := by
  have hDen : 0 < 2*(M+1) := by positivity
  have hNear : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ℓ < C/(2*(M+1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hC hDen))
  have hPos : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
  filter_upwards [hLead,hRest,hNear,hPos] with ℓ hl hr hnear hℓ t ht
  have hMr : M ≤ (C/2)/ℓ := by
    apply (le_div_iff₀ hℓ).mpr
    have hh := (lt_div_iff₀ hDen).mp hnear
    have he : ℓ*(2*(M+1)) = 2*(M*ℓ)+2*ℓ := by ring
    linarith only [hh,hℓ,he]
  have hTriangle : |P ℓ t| ≤ |P ℓ t+R ℓ t| + |R ℓ t| := by
    simpa only [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] using abs_sub_le (P ℓ t+R ℓ t) 0 (R ℓ t)
  have hSplit : C/ℓ = (C/2)/ℓ+(C/2)/ℓ := by ring
  linarith only [hl t ht,hr t ht,hMr,hTriangle,hSplit]

/-- The diagonal pairing in physical coordinates retains its inverse-width
lower bound when both reference coefficients vary continuously. The test
profile `L` is the diagonal flux profile at the centre, after the factor
pairing has been separated. -/
theorem eventually_cirConcentration_physicalDiagonal_ge
    (a q : ℝ × ℝ → ℝ) (ψ L : ℝ → ℝ) (t₀ x₀ B P W : ℝ)
    (ha : Continuous a) (hq : Continuous q) (hψ : Continuous ψ)
    (ha₀ : 0 < a (t₀,x₀)) (hq₀ : 0 < q (t₀,x₀)) (hW : 0 ≤ W)
    (hSupport : ∀ x ∉ Ioo (-1:ℝ) 1, ψ x = 0)
    (hψBound : ∀ x ∈ Icc (-1:ℝ) 1, |ψ x| ≤ P ∧ |B*ψ x| ≤ q (t₀,x₀)/4)
    (hL : ContDiff ℝ 2 L) (hLSupport : HasCompactSupport L)
    (hLFormula : ∀ x, L x = (ψ x)^2/(q (t₀,x₀)*(q (t₀,x₀)+B*ψ x)))
    (hwBound : ∀ x ∈ Icc (-1:ℝ) 1, |deriv (deriv L) x| ≤ W)
    (hEnergy : 0 < ∫ x, (deriv L x)^2) :
    let Pdiag := fun ℓ t => ∫ x,
      a (t₀+ℓ^2*t,x)/(q (t₀+ℓ^2*t,x)+B*ψ ((x-x₀)/ℓ)) *
        (ψ ((x-x₀)/ℓ))^2 * deriv (deriv L) ((x-x₀)/ℓ) / ℓ^2
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-1:ℝ) 1,
      (a (t₀,x₀)*q (t₀,x₀)*(∫ x, (deriv L x)^2)/2)/ℓ ≤ |Pdiag ℓ t| := by
  intro Pdiag
  let w := deriv (deriv L)
  let q₀ := q (t₀,x₀)
  let a₀ := a (t₀,x₀)
  let E := ∫ x, (deriv L x)^2
  let L₀ := fun x => a₀/(q₀+B*ψ x)*(ψ x)^2*w x
  let F := fun ℓ t x =>
    a (t₀+ℓ^2*t,x₀+ℓ*x)/(q (t₀+ℓ^2*t,x₀+ℓ*x)+B*ψ x)*(ψ x)^2*w x
  have hw : Continuous w := by
    have hL₂ : ContDiff ℝ (1+1) L := by simpa only [one_add_one_eq_two] using hL
    exact hL₂.deriv'.continuous_deriv_one
  have hL₀ (s : ℝ) : L₀ s = (a₀*q₀)*(L s*w s) := by
    have hQ : q₀+B*ψ s ≠ 0 := by
      by_cases hs : s ∈ Icc (-1:ℝ) 1
      · have hb := (abs_le.mp (hψBound s hs).2).1
        change -(q₀/4) ≤ B*ψ s at hb
        exact ne_of_gt (by linarith only [hb,hq₀])
      · rw [hSupport s (fun h => hs ⟨h.1.le,h.2.le⟩),mul_zero,add_zero]
        exact hq₀.ne'
    rw [hLFormula s]
    change a₀/(q₀+B*ψ s)*(ψ s)^2*w s = a₀*q₀*((ψ s)^2/(q₀*(q₀+B*ψ s))*w s)
    field_simp [hQ,show q₀ ≠ 0 from hq₀.ne']
  have hLzero (s : ℝ) (hs : s ∉ Ioc (-1:ℝ) 1) : L₀ s = 0 := by
    have hp := hSupport s (fun h => hs ⟨h.1,h.2.le⟩)
    simp only [L₀,hp,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
  have hLPair : (∫ x in (-1:ℝ)..1, L₀ x) = -(a₀*q₀*E) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero hLzero]
    simp_rw [hL₀,integral_const_mul]
    have he := integral_cirConcentratingDiagonalPairing_eq hL hLSupport 0 (ℓ := 1) (by norm_num)
    simp only [sub_zero,div_one,one_pow] at he
    change (∫ x, L x*w x) = -E at he
    rw [he,mul_neg]
  have hRescale (ℓ t : ℝ) (hℓ : 0 < ℓ) : ℓ*Pdiag ℓ t = ∫ s in (-1:ℝ)..1, F ℓ t s := by
    have he (x : ℝ) : a (t₀+ℓ^2*t,x)/(q (t₀+ℓ^2*t,x)+B*ψ ((x-x₀)/ℓ)) *
        (ψ ((x-x₀)/ℓ))^2 * deriv (deriv L) ((x-x₀)/ℓ) = F ℓ t ((x-x₀)/ℓ) := by
      dsimp only [F,w]
      rw [mul_div_cancel₀ _ hℓ.ne',add_sub_cancel]
    have hZero (s : ℝ) (hs : s ∉ Ioc (-1:ℝ) 1) : F ℓ t s = 0 := by
      have hp := hSupport s (fun h => hs ⟨h.1,h.2.le⟩)
      simp only [F,hp,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
    simp_rw [Pdiag,he,integral_div]
    rw [integral_translated_dilated_profile (F ℓ t) x₀ hℓ,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
    field_simp
  have hPos : 0 < a₀*q₀*E := mul_pos (mul_pos ha₀ hq₀) hEnergy
  have hTail : ∀ ε > 0, ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-1:ℝ) 1,
      |ℓ*Pdiag ℓ t - -(a₀*q₀*E)| < ε := by
    intro ε hε
    have hℓ₀ : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
    filter_upwards [hℓ₀,eventually_cirConcentration_diagonalCoefficientIntegral_close a q ψ w t₀ x₀ B P W
      ha hq hψ hw hq₀ hW hψBound hwBound hε] with ℓ hℓ he t ht
    rw [hRescale ℓ t hℓ,← hLPair]
    exact he t ht
  have h := eventually_cirConcentration_pairing_ge_of_uniform_limit (neg_ne_zero.mpr hPos.ne') hTail
  simpa only [abs_neg,abs_of_pos hPos] using h

/-- A tested first-order flux with bounded coefficient stays uniformly
bounded as the price strip shrinks. The first-derivative scaling cancels
the Jacobian of the rescaling. -/
theorem abs_integral_cirConcentration_firstOrder_le (u f : ℝ → ℝ) (x₀ : ℝ)
    {ℓ C : ℝ} (hℓ : 0 < ℓ) (hu : AEMeasurable u volume) (hf : Integrable f)
    (hBound : ∀ᵐ x ∂volume, |u x| ≤ C) :
    |∫ x, u x*f ((x-x₀)/ℓ)/ℓ| ≤ C*(∫ x, |f x|) := by
  let fℓ := fun x => f ((x-x₀)/ℓ)
  have hfℓ : Integrable fℓ := by
    have h := (hf.comp_mul_right' (inv_ne_zero hℓ.ne')).comp_add_right (-x₀)
    simpa only [fℓ,sub_eq_add_neg,div_eq_mul_inv] using h
  have hB : Integrable (fun x => C*|fℓ x|/ℓ) := (hfℓ.abs.const_mul C).div_const ℓ
  have hU : Integrable (fun x => u x*fℓ x/ℓ) := by
    refine hB.mono' ((hu.mul hfℓ.aemeasurable).div_const ℓ).aestronglyMeasurable ?_
    filter_upwards [hBound] with x hx
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hℓ,abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) hℓ.le
  have h := integral_mono_ae hU.abs hB (by
    filter_upwards [hBound] with x hx
    rw [abs_div,abs_of_pos hℓ,abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) hℓ.le)
  rw [integral_div,integral_const_mul,
    integral_translated_dilated_profile (fun x => |f x|) x₀ hℓ] at h
  have hN : |∫ x, u x*fℓ x/ℓ| ≤ ∫ x, |u x*fℓ x/ℓ| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => u x*fℓ x/ℓ)
  exact (hN.trans h).trans_eq (by field_simp)

/-- A concentrated diagonal pairing dominates the full dual norm once
the lower-order pairings have bounded size and the chosen tests have
energy norm of order `1 / √ℓ`. -/
theorem eventually_cirConcentration_wholeDualNorm_ge
    {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set T}
    (P R : ℝ → T → ℝ) (F : ℝ → T → V →L[ℝ] ℝ) (u : ℝ → T → V)
    {C M B : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hB : 0 < B)
    (hLead : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, C/ℓ ≤ |P ℓ t|)
    (hRest : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, |R ℓ t| ≤ M)
    (hTest : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, ‖u ℓ t‖ ≤ B/Real.sqrt ℓ)
    (hPair : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, F ℓ t (u ℓ t) = P ℓ t+R ℓ t) :
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ t ∈ S, (C/2)/(B*Real.sqrt ℓ) ≤ ‖F ℓ t‖ := by
  have hℓ₀ : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
  filter_upwards [hℓ₀,eventually_cirConcentration_wholePairing_ge hC hM hLead hRest,hTest,hPair]
    with ℓ hℓ hGe hT hEval t ht
  exact cirConcentration_dualNorm_ge_of_test hℓ hB (F ℓ t) (u ℓ t) (hT t ht)
    ((hEval t ht).symm ▸ hGe t ht)

/-- At a positive separated perturbation, both fixed-surface flux
remainders have a uniform density bound. The square-root change in the
crossed remainder therefore has an integrable CIR weight without requiring
a bound on the factor value. -/
theorem cirConcentration_normalizedFluxRemainders_abs_le {A b B : ℝ}
    (hb : |A*b| ≤ 1/2) (hB : |A*B| ≤ 1/2) :
    |(1+A*b)/(1+A*B)-1-A*(b-B)| ≤ 5 ∧
      |(1+A*b)/Real.sqrt (1+A*B)-1-A*(b-B/2)| ≤ 5 := by
  have hVal := abs_le.mp hb
  have hmVal := abs_le.mp hB
  have hden : 1/2 ≤ 1+A*B := by linarith only [hmVal.1]
  have hden₀ : 0 < 1+A*B := (by norm_num : (0:ℝ) < 1/2).trans_le hden
  have hroot : 1/2 ≤ Real.sqrt (1+A*B) := by
    have h := Real.sq_sqrt hden₀.le
    nlinarith only [h,hden,Real.sqrt_nonneg (1+A*B)]
  have hroot₀ : 0 < Real.sqrt (1+A*B) := Real.sqrt_pos.mpr hden₀
  have hp : |1+A*b| ≤ 3/2 := abs_le.mpr ⟨by linarith only [hVal.1],by linarith only [hVal.2]⟩
  have horig : |(1+A*b)/(1+A*B)| ≤ 3 := by
    rw [abs_div,abs_of_pos hden₀]
    exact (div_le_iff₀ hden₀).mpr (by linarith only [hp,hden])
  have hcross : |(1+A*b)/Real.sqrt (1+A*B)| ≤ 3 := by
    rw [abs_div,abs_of_pos hroot₀]
    exact (div_le_iff₀ hroot₀).mpr (by linarith only [hp,hroot])
  have hlinear : |A*(b-B)| ≤ 1 := by
    rw [mul_sub]
    exact (abs_sub _ _).trans (by linarith only [hb,hB])
  have hcrossLinear : |A*(b-B/2)| ≤ 3/4 := by
    rw [mul_sub,← mul_div_assoc]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hb,hB]
  constructor
  · refine (abs_sub _ _).trans ?_
    have he := (abs_sub ((1+A*b)/(1+A*B)) 1).trans (add_le_add horig (by norm_num : |(1:ℝ)| ≤ 1))
    linarith only [he,hlinear]
  · refine (abs_sub _ _).trans ?_
    have he := (abs_sub ((1+A*b)/Real.sqrt (1+A*B)) 1).trans (add_le_add hcross (by norm_num : |(1:ℝ)| ≤ 1))
    linarith only [he,hcrossLinear]

end DufetelleMath.MathematicalFinance
