/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LognormalFactorMoments
import DufetelleMath.MathematicalFinance.GammaFactorMoments
import DufetelleMath.MathematicalFinance.NormalizedConditionalFactorVariance
import DufetelleMath.MathematicalFinance.PublishedSquaredReturnCalendar
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Conditional variance budgets derived from the prescribed laws of the factor. -/

open MeasureTheory ProbabilityTheory DufetelleMath.Probability Set
open scoped ENNReal NNReal ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [hSB : StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}

/-- Transfer the conditional relative variance bound from the marginal
moments of the factor on any probability space used for calibration. -/
theorem integral_normalized_condVar_le_of_factor_law (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : @Measurable Ω ℝ mΩ _ X) {ν : Measure ℝ} (hLaw : HasLaw X ν μ)
    (g : ℝ → ℝ) (hg : Measurable g) (hpos : ∀ᵐ x ∂ν, 0 < g x)
    (hV : Integrable (fun x => (g x)^2) ν)
    (hd : Integrable (fun x => (g x-1)^4) ν) (hi : Integrable (fun x => ((g x)^4)⁻¹) ν) :
    let V := g ∘ X
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      Real.sqrt ((∫ x, (g x-1)^4 ∂ν) * (∫ x, ((g x)^4)⁻¹ ∂ν)) := by
  let V := g ∘ X
  have hVm : @Measurable Ω ℝ mΩ _ V := hg.comp hX
  have hVp : ∀ᵐ x ∂μ, 0 < V x := (hLaw.ae_iff (measurableSet_setOfPred.mp (measurableSet_lt measurable_const hg))).mpr hpos
  have hV₂ : MemLp V 2 μ := by
    apply (memLp_two_iff_integrable_sq (μ := μ) (m := mΩ) hVm.aestronglyMeasurable).mpr
    simpa only [Function.comp_def, V] using hLaw.integrable_comp hV
  have hd₂ : MemLp (fun x => (V x-1)^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (μ := μ) (m := mΩ) ((hVm.sub measurable_const).pow_const 2).aestronglyMeasurable).mpr
    change Integrable (fun x => ((V x-1)^2)^2) μ
    simpa only [Function.comp_def, V, ← pow_mul,show (2:ℕ)*2 = 4 from rfl] using hLaw.integrable_comp hd
  have hi₂ : MemLp (fun x => ((V x)^2)⁻¹) 2 μ := by
    apply (memLp_two_iff_integrable_sq (μ := μ) (m := mΩ) ((hVm.pow_const 2).inv).aestronglyMeasurable).mpr
    change Integrable (fun x => (((V x)^2)⁻¹)^2) μ
    simpa only [Function.comp_def, V, inv_pow, ← pow_mul, show (2:ℕ)*2 = 4 from rfl] using hLaw.integrable_comp hi
  have h := integral_normalized_condVar_le_fourth_moments (m₀ := mΩ) (μ := μ) hm V 1 hVm hVp hV₂ hd₂ hi₂
  have hI : (∫ x, (V x-1)^4 ∂μ) = ∫ x, (g x-1)^4 ∂ν := hLaw.integral_comp hd.aestronglyMeasurable
  have hJ : (∫ x, ((V x)^4)⁻¹ ∂μ) = ∫ x, ((g x)^4)⁻¹ ∂ν := hLaw.integral_comp hi.aestronglyMeasurable
  rw [hI,hJ] at h
  exact h

private theorem integrable_centered_fourth_of_integrable_fourth
    {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ}
    (hp : ∀ n : ℕ, Integrable (fun x => g x ^ n) ν) :
    Integrable (fun x => (g x-1)^4) ν := by
  have h1 : Integrable g ν := by simpa only [pow_one] using hp 1
  have h (x : ℝ) : (g x-1)^4 = g x^4-4*g x^3+6*g x^2-4*g x+1 := by ring
  simp_rw [h]
  exact ((((hp 4).sub ((hp 3).const_mul 4)).add ((hp 2).const_mul 6)).sub (h1.const_mul 4)).add
    (integrable_const 1)

/-- The lognormal budget remains valid when the actual Gaussian variance
is any value below the printed upper variance. -/
theorem integral_normalized_condVar_le_logGaussian_budget (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : @Measurable Ω ℝ mΩ _ X) {b : ℝ} {v : ℝ≥0} (hLaw : HasLaw X (gaussianReal b v) μ)
    {z : ℝ} (hz : (v : ℝ) ≤ z) :
    let V := normalizedLognormalFactor b v ∘ X
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      Real.sqrt ((Real.exp (6*z) - 4*Real.exp (3*z) + 6*Real.exp z - 3) * Real.exp (10*z)) := by
  let g := normalizedLognormalFactor b v
  have hg : Measurable g := by
    change Measurable fun x : ℝ => Real.exp (x - b - (v : ℝ)/2)
    exact ((measurable_id.sub measurable_const).sub measurable_const).exp
  have hpow (n : ℕ) : Integrable (fun x => g x ^ n) (gaussianReal b v) := by
    simpa only [Real.rpow_natCast] using integrable_normalizedLognormalFactor_rpow b v (n : ℝ)
  have hd := integrable_centered_fourth_of_integrable_fourth hpow
  have he (x : ℝ) : g x ^ (-4 : ℝ) = ((g x)^4)⁻¹ := by
    rw [Real.rpow_neg (show 0 ≤ g x from (Real.exp_pos _).le)]
    norm_cast
  have hi := integrable_normalizedLognormalFactor_rpow b v (-4)
  change Integrable (fun x => g x ^ (-4 : ℝ)) (gaussianReal b v) at hi
  simp_rw [he] at hi
  have h := integral_normalized_condVar_le_of_factor_law (mΩ := mΩ) (μ := μ) hm X hX hLaw g hg
    (ae_of_all _ fun _ => Real.exp_pos _) (hpow 2) hd hi
  change _ ≤ Real.sqrt ((∫ x, (normalizedLognormalFactor b v x-1)^4 ∂gaussianReal b v) *
    (∫ x, ((normalizedLognormalFactor b v x)^4)⁻¹ ∂gaussianReal b v)) at h
  rw [centeredFourthMoment_normalizedLognormalFactor, inverseFourthMoment_normalizedLognormalFactor] at h
  refine h.trans (Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ (Real.exp_nonneg _) ?_))
  · exact monotoneOn_logGaussianCenteredFourthMoment v.coe_nonneg (v.coe_nonneg.trans hz) hz
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (by norm_num))
  · exact expOUFourthMoment_nonneg (v.coe_nonneg.trans hz)

/-- The published stationary factor budget holds for every coupling with
the mean-one gamma law of shape 12. -/
theorem integral_normalized_condVar_le_gamma_shape12_budget (hm : m ≤ mΩ)
    (V : Ω → ℝ) (hV : @Measurable Ω ℝ mΩ _ V) (hLaw : HasLaw V (gammaMeasure 12 12) μ) :
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      Real.sqrt ((3/(12:ℝ)^2 + 6/(12:ℝ)^3) * ((12:ℝ)^4/(11*10*9*8))) := by
  let _ : IsProbabilityMeasure (gammaMeasure 12 12) := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hp : ∀ᵐ x ∂gammaMeasure 12 12, 0 < x := by
    rw [gammaMeasure, show gammaPDF 12 12 = fun x => ENNReal.ofReal (gammaPDFReal 12 12 x) from rfl,
      ae_withDensity_iff (measurable_gammaPDFReal 12 12).ennreal_ofReal]
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx hn
    by_contra! h
    apply hn
    have hh : x < 0 := lt_of_le_of_ne h hx
    exact gammaPDF_of_neg (a := 12) (r := 12) hh
  have hpow (n : ℕ) : Integrable (fun x => x^n) (gammaMeasure 12 12) := by
    simpa only [Real.rpow_natCast] using
      integrable_gammaMeasure_rpow (a := 12) (r := 12) (t := n) (by norm_num) (by norm_num) (by positivity)
  have hd := integrable_centered_fourth_of_integrable_fourth (g := id) hpow
  have he (x : ℝ) : x ^ (-4 : ℝ) = (x^4)⁻¹ := by
    rw [show (-4 : ℝ) = (↑(-(4 : ℤ)) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    norm_num
  have hi := integrable_gammaMeasure_rpow (a := 12) (r := 12) (t := -4) (by norm_num) (by norm_num) (by norm_num)
  simp_rw [he] at hi
  have h := integral_normalized_condVar_le_of_factor_law (mΩ := mΩ) (μ := μ) hm V hV hLaw id measurable_id hp (hpow 2) hd hi
  simpa only [id_eq, Function.id_comp, centeredFourthMoment_gamma_shape12, inverseFourthMoment_gamma_shape12] using h

/-- The bounded example's profile satisfies the exact interval assumptions
used to verify the first row of the calendar. -/
theorem publishedBoundedFactor_mem_Icc (x : ℝ) :
    1 + Real.tanh x / 50 ∈ Icc (49/50 : ℝ) (51/50 : ℝ) := by
  constructor
  · linarith [Real.neg_one_lt_tanh x]
  · linarith [Real.tanh_lt_one x]

/-- The stationary gamma budget of the numerical verifier follows from the
actual gamma marginal, irrespective of how it is coupled to the price. -/
theorem publishedGammaFactorVariance_le_calendar (hm : m ≤ mΩ)
    (V : Ω → ℝ) (hV : @Measurable Ω ℝ mΩ _ V) (hLaw : HasLaw V (gammaMeasure 12 12) μ)
    (market block : Fin 3) :
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      ((publishedSquaredReturnCalendar 3 market block).daily.factorVariance : ℝ) := by
  refine (integral_normalized_condVar_le_gamma_shape12_budget (mΩ := mΩ) (μ := μ) hm V hV hLaw).trans ?_
  have h := squaredReturnPrintedFactorBudget_le_verified 3
  change Real.sqrt (((3/12^2 + 6/12^3) * (12^4/(11*10*9*8)) : ℚ) : ℝ) ≤ _ at h
  push_cast at h
  exact h

/-- Each numerical lognormal row covers all smaller Gaussian log variances. -/
theorem publishedLogGaussianFactorVariance_le_calendar (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : @Measurable Ω ℝ mΩ _ X) {b : ℝ} {v : ℝ≥0}
    (hLaw : HasLaw X (gaussianReal b v) μ)
    (wide : Bool) (hVariance : (v : ℝ) ≤ if wide then (1:ℝ)/4 else 1/400)
    (market block : Fin 3) :
    let V := normalizedLognormalFactor b v ∘ X
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      ((publishedSquaredReturnCalendar (if wide then 2 else 1) market block).daily.factorVariance : ℝ) := by
  have h := integral_normalized_condVar_le_logGaussian_budget (mΩ := mΩ) (μ := μ) hm X hX hLaw hVariance
  cases wide
  · refine h.trans ?_
    have hq := squaredReturnPrintedFactorBudget_le_verified 1
    change Real.sqrt ((Real.exp (6*((1/400 : ℚ) : ℝ)) -
      4*Real.exp (3*((1/400 : ℚ) : ℝ)) + 6*Real.exp ((1/400 : ℚ) : ℝ) -3) *
      Real.exp (10*((1/400 : ℚ) : ℝ))) ≤ _ at hq
    push_cast at hq
    exact hq
  · refine h.trans ?_
    have hq := squaredReturnPrintedFactorBudget_le_verified 2
    change Real.sqrt ((Real.exp (6*((1/4 : ℚ) : ℝ)) -
      4*Real.exp (3*((1/4 : ℚ) : ℝ)) + 6*Real.exp ((1/4 : ℚ) : ℝ) -3) *
      Real.exp (10*((1/4 : ℚ) : ℝ))) ≤ _ at hq
    push_cast at hq
    exact hq

omit hSB in
/-- The bounded profile of the manuscript satisfies the first row's
verified normalized conditional variance budget. -/
theorem publishedBoundedFactorVariance_le_calendar (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : @Measurable Ω ℝ mΩ _ X) (market block : Fin 3) :
    let V := fun x => 1 + Real.tanh (X x)/50
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      ((publishedSquaredReturnCalendar 0 market block).daily.factorVariance : ℝ) := by
  let V := fun x => 1 + Real.tanh (X x)/50
  have hMeas : @Measurable Ω ℝ mΩ _ V := by
    simp_rw [V, Real.tanh_eq_sinh_div_cosh]
    exact measurable_const.add ((hX.sinh.div hX.cosh).div_const 50)
  have h := integral_normalized_condVar_le_of_bounds (m₀ := mΩ) (μ := μ) hm V
    hMeas.aemeasurable (l := 49/50) (L := 51/50) (by norm_num) (by norm_num)
    (ae_of_all _ fun x => publishedBoundedFactor_mem_Icc (X x))
  refine h.trans ?_
  have hq := squaredReturnPrintedFactorBudget_le_verified 0
  change ((((51/50 - 49/50)^2 / (4*(51/50)*(49/50))) : ℚ) : ℝ) ≤ _ at hq
  push_cast at hq
  exact hq

end DufetelleMath.MathematicalFinance
