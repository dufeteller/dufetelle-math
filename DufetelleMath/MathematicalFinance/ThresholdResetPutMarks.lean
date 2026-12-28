/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Decomposition of a capped reset put into products of two price marks. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The first price mark on the interval between a layer and the reset threshold. -/
noncomputable def thresholdResetPutFirstMark (B u x : ℝ) : ℝ :=
  (Icc u B).indicator (fun x => Real.exp (u - x)) x

/-- The put payoff at terminal log-price `z` with reset at `x` and a cap on eligibility at `B`. -/
noncomputable def thresholdResetPut (B x z : ℝ) : ℝ :=
  (Iic B).indicator (fun x => max (1 - Real.exp (z - x)) 0) x

/-- For eligible reset prices, only the layers between terminal and reset log-price contribute. -/
theorem thresholdResetPut_marks_apply (B u x z : ℝ) :
    thresholdResetPutFirstMark B u x * (Iic u).indicator (fun _ : ℝ => (1 : ℝ)) z =
      if x ≤ B then (Icc z x).indicator (fun u => Real.exp (u - x)) u else 0 := by
  by_cases hx : x ≤ B <;> by_cases hu : u ≤ x <;> by_cases hz : z ≤ u <;>
    simp [thresholdResetPutFirstMark,mem_Icc,mem_Iic,hx,hu,hz]

/-- The capped reset put is the integral of a reset mark times a terminal digital mark. -/
theorem thresholdResetPut_eq_integral_marks (B x z : ℝ) :
    thresholdResetPut B x z = ∫ u, thresholdResetPutFirstMark B u x *
      (Iic u).indicator (fun _ : ℝ => (1 : ℝ)) z := by
  simp_rw [thresholdResetPut_marks_apply]
  by_cases hx : x ≤ B
  · rw [thresholdResetPut,indicator_of_mem (show x ∈ Iic B from hx)]
    simp only [hx,ite_true]
    rw [integral_indicator measurableSet_Icc]
    by_cases hz : z ≤ x
    · have hExp : Real.exp (z - x) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hz)
      rw [max_eq_left (sub_nonneg.mpr hExp),integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hz]
      simp only [Real.exp_sub,div_eq_mul_inv,intervalIntegral.integral_mul_const,integral_exp]
      field_simp [Real.exp_ne_zero]
    · have hExp : 1 ≤ Real.exp (z - x) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr (le_of_not_ge hz))
      rw [max_eq_right (sub_nonpos.mpr hExp),Icc_eq_empty (by linarith),setIntegral_empty]
  · rw [thresholdResetPut,indicator_of_notMem (show x ∉ Iic B from hx)]
    simp [hx]

/-- The expected capped reset put is the integral of the prices of its double marks. -/
theorem integral_thresholdResetPut_eq_integral_markPrices (B : ℝ) (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] :
    (∫ p, thresholdResetPut B p.1 p.2 ∂μ) = ∫ u, ∫ p, thresholdResetPutFirstMark B u p.1 *
      (Iic u).indicator (fun _ : ℝ => (1 : ℝ)) p.2 ∂μ := by
  let f (p : (ℝ × ℝ) × ℝ) := thresholdResetPutFirstMark B p.2 p.1.1 *
    (Iic p.2).indicator (fun _ : ℝ => (1 : ℝ)) p.1.2
  let A : Set ((ℝ × ℝ) × ℝ) := {p | p.2 ≤ p.1.1 ∧ p.1.1 ≤ B ∧ p.1.2 ≤ p.2}
  have hA : MeasurableSet A := (measurableSet_le measurable_snd measurable_fst.fst).inter
    ((measurableSet_le measurable_fst.fst measurable_const).inter (measurableSet_le measurable_fst.snd measurable_snd))
  have hf : Measurable f := by
    have he : f = A.indicator (fun p => Real.exp (p.2 - p.1.1)) := by
      funext p
      by_cases h₁ : p.2 ≤ p.1.1 <;> by_cases h₂ : p.1.1 ≤ B <;> by_cases h₃ : p.1.2 ≤ p.2 <;>
        simp [f,A,thresholdResetPutFirstMark,indicator_apply,h₁,h₂,h₃]
    rw [he]
    exact ((measurable_snd.sub measurable_fst.fst).exp).indicator hA
  have hslice (p : ℝ × ℝ) : Integrable (fun u => f (p,u)) volume := by
    simp_rw [f,thresholdResetPut_marks_apply]
    by_cases h : p.1 ≤ B
    · simp only [h,ite_true]
      have hc : Continuous (fun u : ℝ => Real.exp (u - p.1)) :=
        Real.continuous_exp.comp (continuous_id.sub continuous_const)
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    · simp [h]
  have hn (p : (ℝ × ℝ) × ℝ) : ‖f p‖ = f p := by
    apply Real.norm_of_nonneg
    apply mul_nonneg <;> apply indicator_nonneg
    · exact fun _ _ => (Real.exp_pos _).le
    · exact fun _ _ => zero_le_one
  have hNorm : Integrable (fun p => ∫ u, ‖f (p,u)‖) μ := by
    apply Integrable.of_bound (hf.aestronglyMeasurable.norm.integral_prod_right') 1
    filter_upwards with p
    simp_rw [hn]
    rw [show (∫ u, f (p,u)) = thresholdResetPut B p.1 p.2 from (thresholdResetPut_eq_integral_marks B p.1 p.2).symm]
    rw [thresholdResetPut,indicator_apply]
    split
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one
    · simpa only [norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
  have hProd : Integrable f (μ.prod volume) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hslice,hNorm⟩
  simp_rw [thresholdResetPut_eq_integral_marks]
  exact integral_integral_swap hProd

end DufetelleMath.MathematicalFinance
