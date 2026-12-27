/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.PositiveOccupationAverage
import DufetelleMath.MathematicalFinance.ExpOUFactorPowerMoments

/-! Reciprocal terminal Jacobian moments under polynomial variance-clock bounds. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- The polynomial lower Jacobian bound transfers moments of the clock
and its inverse to moments of the reciprocal of the terminal Jacobian. -/
theorem varianceClock_terminal_jacobian_inv_memLp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A J : Ω → ℝ} (hAm : Measurable A) (hJm : Measurable J)
    (hA : ∀ᵐ ω ∂μ, 0 < A ω)
    {lo C p : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C) (hp : 0 < p)
    (hBound : ∀ᵐ ω ∂μ, lo*Real.sqrt (A ω)/(1+C*A ω) ≤ J ω)
    (hPlus : Integrable (fun ω => (A ω)^(p/2)) μ)
    (hMinus : Integrable (fun ω => (A ω)^(-p/2)) μ) :
    MemLp (fun ω => (J ω)⁻¹) (ENNReal.ofReal p) μ := by
  let V := fun ω => (A ω)^(1/2 : ℝ)
  let U := fun ω => (A ω)^(-1/2 : ℝ)
  have hmV : Measurable V := hAm.pow_const _
  have hmU : Measurable U := hAm.pow_const _
  have hV : MemLp V (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hmV.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hp.le]
    apply hPlus.congr
    filter_upwards [hA] with ω hω
    dsimp only [V]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.le _),← Real.rpow_mul hω.le]
    congr 1
    ring
  have hU : MemLp U (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hmU.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hp.le]
    apply hMinus.congr
    filter_upwards [hA] with ω hω
    dsimp only [U]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.le _),← Real.rpow_mul hω.le]
    congr 1
    ring
  apply ((hU.add (hV.const_mul C)).const_mul lo⁻¹).mono' hJm.inv.aestronglyMeasurable
  filter_upwards [hA,hBound] with ω hω hJ
  have hDen : 0 < 1+C*A ω := by positivity
  have hSq : 0 < Real.sqrt (A ω) := Real.sqrt_pos.mpr hω
  have hL : 0 < lo*Real.sqrt (A ω)/(1+C*A ω) := by positivity
  have hPos : 0 < J ω := hL.trans_le hJ
  have hI := inv_anti₀ hL hJ
  rw [inv_div] at hI
  have hS : V ω = Real.sqrt (A ω) := (Real.sqrt_eq_rpow _).symm
  have hUn : U ω = (Real.sqrt (A ω))⁻¹ := by
    dsimp only [U]
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hω.le,neg_div]
  change ‖(J ω)⁻¹‖ ≤ lo⁻¹*(U ω+C*V ω)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hPos.le),hS,hUn]
  refine hI.trans_eq ?_
  field_simp [hlo.ne',hSq.ne']
  rw [Real.sq_sqrt hω.le]

/-- Positive and inverse time-slice moments give reciprocal Jacobian
moments for the unnormalized cell clock. -/
theorem varianceClock_terminal_jacobian_inv_memLp_of_slice_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (q : ℝ → Ω → ℝ)
    (hqm : Measurable (Function.uncurry q)) (hq : ∀ t ω, 0 < q t ω)
    (hqI : Integrable (Function.uncurry q) ((volume.restrict (Ioc a b)).prod μ))
    {J : Ω → ℝ} (hJm : Measurable J) {lo C p Mplus Mminus : ℝ}
    (hlo : 0 < lo) (hC : 0 ≤ C) (hp : 2 ≤ p) :
    let A := fun ω => ∫ t in a..b,q t ω
    let τ := volume.restrict (Ioc a b)
    (∀ᵐ t ∂τ, Integrable (fun ω => (q t ω)^(p/2)) μ ∧ (∫ ω,(q t ω)^(p/2) ∂μ) ≤ Mplus) →
    (∀ᵐ t ∂τ, Integrable (fun ω => (q t ω)^(-p/2)) μ ∧ (∫ ω,(q t ω)^(-p/2) ∂μ) ≤ Mminus) →
    (∀ᵐ ω ∂μ, lo*Real.sqrt (A ω)/(1+C*A ω) ≤ J ω) →
    MemLp (fun ω => (J ω)⁻¹) (ENNReal.ofReal p) μ := by
  intro A τ hPlus hMinus hJ
  let Δ := b-a
  let H := fun ω => A ω/Δ
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hAeq (ω : Ω) : A ω = ∫ t,q t ω ∂τ := intervalIntegral.integral_of_le hab.le
  have hAm : Measurable A := by
    rw [show A = fun ω => ∫ t,q t ω ∂τ from funext hAeq]
    exact (hqm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hA₀ : ∀ᵐ ω ∂μ, 0 < A ω := by
    have hqPath := ((integrable_prod_iff' hqm.aestronglyMeasurable).1 hqI).1
    filter_upwards [hqPath] with ω hω
    rw [hAeq,integral_pos_iff_support_of_nonneg (fun t => (hq t ω).le) hω]
    have hSupport : Function.support (fun t => q t ω) = univ := by
      ext t
      simp only [Function.mem_support,mem_univ,iff_true]
      exact (hq t ω).ne'
    rw [hSupport,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr hΔ
  have hP : Integrable (fun ω => (H ω)^(p/2)) μ :=
    (integral_rpow_interval_average_le μ hab q hqm (fun t ω => (hq t ω).le) hqI
      (show 1 ≤ p/2 by linarith only [hp]) hPlus).1
  have hN : Integrable (fun ω => (H ω)^(-p/2)) μ := by
    have hSlice : ∀ᵐ t ∂τ, Integrable (fun ω => (q t ω)^(-(p/2))) μ ∧
        (∫ ω,(q t ω)^(-(p/2)) ∂μ) ≤ Mminus := by simpa only [neg_div] using hMinus
    have h := integral_inverse_rpow_interval_average_le μ hab q hqm hqI
      (ae_of_all _ fun z => hq z.1 z.2) (show 0 < p/2 by linarith only [hp]) hSlice
    simpa only [neg_div] using h.1
  have hScale (r : ℝ) (hR : Integrable (fun ω => (H ω)^r) μ) :
      Integrable (fun ω => (A ω)^r) μ := by
    apply (hR.mul_const (Δ^r)).congr
    filter_upwards [hA₀] with ω hω
    dsimp only [H]
    rw [← Real.mul_rpow (div_nonneg hω.le hΔ.le) hΔ.le,div_mul_cancel₀ _ hΔ.ne']
  exact varianceClock_terminal_jacobian_inv_memLp μ hAm hJm hA₀ hlo hC
    (zero_lt_two.trans_le hp) hJ (hScale _ hP) (hScale _ hN)

/-- For exp-OU lognormal slices, the independent clock may be weighted
by any measurable correlation factor bounded above and away from zero.
The reciprocal of a terminal Jacobian satisfying the polynomial lower
bound has every finite positive moment. -/
theorem expOU_terminal_jacobian_inv_memLp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b)
    (Y : ℝ → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (v : ℝ → ℝ≥0) (hv : Measurable v) (vUpper : ℝ≥0)
    {θ : ℝ} (hθ : 0 < θ)
    (hLaw : ∀ t ∈ Ioc a b, HasLaw (Y t) (gaussianReal 0 (v t)) μ)
    (hUp : ∀ t ∈ Ioc a b, v t ≤ vUpper)
    (w : ℝ → Ω → ℝ) (hw : Measurable (Function.uncurry w))
    {wLo wHi : ℝ} (hwLo : 0 < wLo) (hwBounds : ∀ t ω, w t ω ∈ Icc wLo wHi)
    {J : Ω → ℝ} (hJm : Measurable J) {lo C p : ℝ}
    (hlo : 0 < lo) (hC : 0 ≤ C) :
    let A := fun ω => ∫ t in a..b,w t ω*expOUNormalizedFactor θ (v t) (Y t ω)
    (∀ᵐ ω ∂μ, lo*Real.sqrt (A ω)/(1+C*A ω) ≤ J ω) →
    MemLp (fun ω => (J ω)⁻¹) (ENNReal.ofReal p) μ := by
  intro A hJ
  let τ := volume.restrict (Ioc a b)
  let V := fun t ω => expOUNormalizedFactor θ (v t) (Y t ω)
  let q := fun t ω => w t ω*V t ω
  let c := fun r : ℝ => if 0 ≤ r then wHi^r else wLo^r
  let M := fun r => c r*(θ^r*Real.exp ((vUpper : ℝ)*max (r^2-r) 0/2))
  have hV₀ (t : ℝ) (ω : Ω) : 0 < V t ω := mul_pos hθ (Real.exp_pos _)
  have hW₀ (t : ℝ) (ω : Ω) : 0 < w t ω := hwLo.trans_le (hwBounds t ω).1
  have hq₀ (t : ℝ) (ω : Ω) : 0 < q t ω := mul_pos (hW₀ t ω) (hV₀ t ω)
  have hVm : Measurable (Function.uncurry V) := by
    unfold Function.uncurry V expOUNormalizedFactor
    exact measurable_const.mul ((hY.sub (((measurable_coe_nnreal_real.comp hv).comp measurable_fst).div_const 2)).exp)
  have hqm : Measurable (Function.uncurry q) := hw.mul hVm
  have hc (r : ℝ) : 0 ≤ c r := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    have hHi : 0 ≤ wHi := (hW₀ a ω).le.trans (hwBounds a ω).2
    unfold c
    split <;> positivity
  have hSlice (r : ℝ) (t : ℝ) (ht : t ∈ Ioc a b) :
      Integrable (fun ω => (q t ω)^r) μ ∧ (∫ ω,(q t ω)^r ∂μ) ≤ M r := by
    have hV := expOU_normalized_factor_power_moment μ (Y t) (v t) θ r hθ (hLaw t ht)
    have hDom (ω : Ω) : (q t ω)^r ≤ c r*(V t ω)^r := by
      rw [show q t ω = w t ω*V t ω from rfl,Real.mul_rpow (hW₀ t ω).le (hV₀ t ω).le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hV₀ t ω).le _)
      unfold c
      split_ifs with hr
      · exact Real.rpow_le_rpow (hW₀ t ω).le (hwBounds t ω).2 hr
      · exact Real.rpow_le_rpow_of_nonpos hwLo (hwBounds t ω).1 (le_of_not_ge hr)
    have hI : Integrable (fun ω => (q t ω)^r) μ := by
      apply (hV.1.const_mul (c r)).mono'
        (((hqm.comp (measurable_const.prodMk measurable_id)).pow_const r).aestronglyMeasurable)
      filter_upwards with ω
      change ‖(q t ω)^r‖ ≤ c r*(V t ω)^r
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hq₀ t ω).le _)]
      exact hDom ω
    refine ⟨hI,(integral_mono hI (hV.1.const_mul (c r)) hDom).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (expOU_normalized_factor_power_moment_bound μ (Y t) (v t) vUpper θ r hθ (hUp t ht) (hLaw t ht))
      (hc r)
  have hqI : Integrable (Function.uncurry q) (τ.prod μ) := by
    apply (integrable_prod_iff hqm.aestronglyMeasurable).2
    have hA : ∀ᵐ t ∂τ, Integrable (q t) μ ∧ (∫ ω,q t ω ∂μ) ≤ M 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa only [Real.rpow_one] using hSlice 1 t ht
    refine ⟨hA.mono (fun _ h => h.1),?_⟩
    apply (integrable_const (M 1)).mono' hqm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hA] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (hq₀ t ω).le)).le.trans ht.2
  let r := max 2 p
  have hr : 2 ≤ r := le_max_left _ _
  have hR : MemLp (fun ω => (J ω)⁻¹) (ENNReal.ofReal r) μ := by
    apply varianceClock_terminal_jacobian_inv_memLp_of_slice_moments μ hab q hqm hq₀ hqI hJm
      hlo hC hr (Mplus := M (r/2)) (Mminus := M (-r/2))
    · exact (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hSlice (r/2) t ht)
    · exact (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hSlice (-r/2) t ht)
    · exact hJ
  exact hR.mono_exponent (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end DufetelleMath.MathematicalFinance
