/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A lower probability bound from two moments. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- A lower first moment and an upper second moment force a
positive-probability event where the variable reaches half of the
first moment lower bound. -/
theorem measureReal_half_mean_lower_bound_of_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (h₀ : ∀ w, 0 ≤ X w) (h₂ : MemLp X 2 μ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hMean : m ≤ ∫ w, X w ∂μ) (hSecond : (∫ w, (X w)^2 ∂μ) ≤ M) :
    m^2/(4*M) ≤ μ.real {w | m/2 ≤ X w} := by
  let S := {w | m/2 ≤ X w}
  have hS : MeasurableSet S := measurableSet_le measurable_const hX
  have hI : Integrable X μ := h₂.integrable (by norm_num)
  have hComp : (∫ w in Sᶜ, X w ∂μ) ≤ m/2 := by
    refine (setIntegral_mono_on hI.integrableOn (integrableOn_const (C := (m/2)) (measure_ne_top μ _))
      hS.compl ?_).trans ?_
    · intro w hw
      exact (not_le.mp (show ¬m/2 ≤ X w from hw)).le
    · rw [setIntegral_const,smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  have hMass : m/2 ≤ ∫ w in S, X w ∂μ := by
    have hSum := integral_add_compl hS hI
    linarith only [hComp,hSum,hMean]
  let H := S.indicator (fun _ => (1:ℝ))
  have hH : MemLp H 2 μ := memLp_indicator_const 2 hS 1 (Or.inr (measure_ne_top μ S))
  have hHH : (fun w => ‖H w‖^2) = H := by
    funext w
    by_cases hw : w ∈ S <;> simp [H,hw]
  have hHH' : (∫ w, ‖H w‖^2 ∂μ) = μ.real S := by
    rw [hHH,show H = S.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator hS,
      setIntegral_const,smul_eq_mul,mul_one]
  have hXH : (fun w => ‖X w‖*‖H w‖) = S.indicator X := by
    funext w
    by_cases hw : w ∈ S <;> simp [H,hw,Real.norm_of_nonneg (h₀ w)]
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (show MemLp X (ENNReal.ofReal 2) μ by simpa using h₂)
    (show MemLp H (ENNReal.ofReal 2) μ by simpa using hH)
  have hCS : (∫ w in S, X w ∂μ) ≤
      Real.sqrt (∫ w, (X w)^2 ∂μ) * Real.sqrt (μ.real S) := by
    rw [← integral_indicator hS,← hXH,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← hHH']
    simpa [Real.norm_of_nonneg (h₀ _)] using hHolder
  have hProd : m/2 ≤ Real.sqrt M * Real.sqrt (μ.real S) :=
    hMass.trans (hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSecond) (Real.sqrt_nonneg _)))
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ m/2) hProd 2
  rw [mul_pow,Real.sq_sqrt hM.le,Real.sq_sqrt measureReal_nonneg] at hSq
  exact (div_le_iff₀ (by positivity : 0 < 4*M)).2 (by nlinarith only [hSq])

end DufetelleMath.Probability
