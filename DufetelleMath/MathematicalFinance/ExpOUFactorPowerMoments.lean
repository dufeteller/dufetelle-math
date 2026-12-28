/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.InverseMomentAveraging
import DufetelleMath.MathematicalFinance.ExpOUMomentPriceKernels

/-! Positive and inverse moments of the normalized exp-OU factor. -/

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- All real moments of a normalized exp-OU factor exist and have
their exact lognormal value under the centered Gaussian marginal. -/
theorem expOU_normalized_factor_power_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (v : ℝ≥0) (θ p : ℝ) (hθ : 0 < θ) (hY : HasLaw Y (gaussianReal 0 v) μ) :
    Integrable (fun ω => (expOUNormalizedFactor θ v (Y ω))^p) μ ∧
    (∫ ω, (expOUNormalizedFactor θ v (Y ω))^p ∂μ) =
      θ^p*Real.exp ((v : ℝ)*(p^2-p)/2) := by
  let c := θ^p*Real.exp (-(v : ℝ)*p/2)
  have he (ω : Ω) : (expOUNormalizedFactor θ v (Y ω))^p = c*Real.exp (p*Y ω) := by
    unfold expOUNormalizedFactor c
    rw [Real.mul_rpow hθ.le (Real.exp_pos _).le,← Real.exp_mul,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hM : Measurable (fun x : ℝ => Real.exp (p*x)) := by fun_prop
  have hI : Integrable (fun ω => Real.exp (p*Y ω)) μ :=
    hY.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) p)
  have hG : (∫ ω, Real.exp (p*Y ω) ∂μ) = Real.exp ((v : ℝ)*p^2/2) := by
    have hh := hY.integral_comp hM.aestronglyMeasurable
    change (∫ ω, Real.exp (p*Y ω) ∂μ) = _ at hh
    rw [hh]
    simpa only [mgf,id_eq,zero_mul,zero_add] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) p
  refine ⟨(hI.const_mul c).congr (ae_of_all _ fun ω => (he ω).symm),?_⟩
  simp_rw [he,integral_const_mul,hG]
  unfold c
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- A common upper bound on the Gaussian log variance gives a
uniform exp-OU moment bound, also for negative powers. -/
theorem expOU_normalized_factor_power_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (v vUpper : ℝ≥0) (θ p : ℝ) (hθ : 0 < θ) (hv : v ≤ vUpper)
    (hY : HasLaw Y (gaussianReal 0 v) μ) :
    (∫ ω, (expOUNormalizedFactor θ v (Y ω))^p ∂μ) ≤
      θ^p*Real.exp ((vUpper : ℝ)*max (p^2-p) 0/2) := by
  rw [(expOU_normalized_factor_power_moment μ Y v θ p hθ hY).2]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.rpow_nonneg hθ.le _)
  have hv₀ := v.coe_nonneg
  have hUp : (v : ℝ) ≤ vUpper := hv
  calc
    _ ≤ (v : ℝ)*max (p^2-p) 0/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hv₀) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hUp (le_max_right _ _)) (by norm_num)

/-- For exp-OU with centered Gaussian log-factor slices of bounded
variance, all inverse moments of the time-averaged factor are bounded
uniformly over positive-length intervals. This includes the stationary
and point-start Gaussian marginal variance curves. -/
theorem expOU_interval_average_inverse_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (Y : ℝ → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (v : ℝ → ℝ≥0) (hv : Measurable v) (vUpper : ℝ≥0) {θ q : ℝ}
    (hθ : 0 < θ) (hq : 0 < q)
    (hLaw : ∀ t ∈ Ioc a b, HasLaw (Y t) (gaussianReal 0 (v t)) μ)
    (hUp : ∀ t ∈ Ioc a b, v t ≤ vUpper) :
    let H := fun ω => (∫ t in a..b, expOUNormalizedFactor θ (v t) (Y t ω))/(b-a)
    Integrable (fun ω => (H ω)^(-q)) μ ∧
    (∫ ω, (H ω)^(-q) ∂μ) ≤ θ^(-q)*Real.exp ((vUpper : ℝ)*(q^2+q)/2) := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let V := fun t ω => expOUNormalizedFactor θ (v t) (Y t ω)
  have hVm : Measurable (Function.uncurry V) := by
    unfold Function.uncurry V expOUNormalizedFactor
    exact measurable_const.mul ((hY.sub (((measurable_coe_nnreal_real.comp hv).comp measurable_fst).div_const 2)).exp)
  have hV₀ (t ω) : 0 < V t ω := mul_pos hθ (Real.exp_pos _)
  have hVI : Integrable (Function.uncurry V) (ν.prod μ) := by
    apply (integrable_prod_iff hVm.aestronglyMeasurable).2
    have hMean : ∀ᵐ t ∂ν, Integrable (V t) μ ∧ (∫ ω, V t ω ∂μ) = θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa only [V,Real.rpow_one,one_pow,sub_self,mul_zero,zero_div,Real.exp_zero,mul_one] using
        expOU_normalized_factor_power_moment μ (Y t) (v t) θ 1 hθ (hLaw t ht)
    refine ⟨hMean.mono fun _ h => h.1,?_⟩
    apply (integrable_const θ).congr
    filter_upwards [hMean] with t ht
    have he : (∫ ω, ‖V t ω‖ ∂μ) = ∫ ω, V t ω ∂μ := integral_congr_ae
      (ae_of_all _ fun ω => Real.norm_of_nonneg (hV₀ t ω).le)
    exact ht.2.symm.trans he.symm
  have hSlice : ∀ᵐ t ∂ν, Integrable (fun ω => (V t ω)^(-q)) μ ∧
      (∫ ω, (V t ω)^(-q) ∂μ) ≤ θ^(-q)*Real.exp ((vUpper : ℝ)*(q^2+q)/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine ⟨(expOU_normalized_factor_power_moment μ (Y t) (v t) θ (-q) hθ (hLaw t ht)).1,?_⟩
    have he : max ((-q)^2-(-q)) 0 = q^2+q := by
      rw [neg_sq,sub_neg_eq_add,max_eq_left (by positivity)]
    have h := expOU_normalized_factor_power_moment_bound μ (Y t) (v t) vUpper θ (-q) hθ (hUp t ht) (hLaw t ht)
    rwa [he] at h
  exact DufetelleMath.Probability.integral_inverse_rpow_interval_average_le μ hab V hVm hVI
    (ae_of_all _ fun z => hV₀ z.1 z.2) hq hSlice

end DufetelleMath.MathematicalFinance
