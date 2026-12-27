/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Expected quadratic remainders with square-integrable weights. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

private theorem integral_mul_le_sqrt_sq_mul_sqrt_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hg₀ : ∀ᵐ ω ∂μ, 0 ≤ g ω) :
    (∫ ω, f ω*g ω ∂μ) ≤ Real.sqrt (∫ ω, (f ω)^2 ∂μ) * Real.sqrt (∫ ω, (g ω)^2 ∂μ) := by
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow,one_div] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf₀ hg₀
      (by simpa using hf) (by simpa using hg)

/-- A square-integrable nonnegative weight transfers a pathwise quadratic
residual to an expected quadratic residual using a fourth moment. -/
theorem integrable_expected_weighted_quadratic_residual_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P A D : Ω → ℝ} (hPm : AEStronglyMeasurable P μ) (hA : MemLp A 2 μ)
    (hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hDm : AEStronglyMeasurable D μ)
    (hD : Integrable (fun ω => (D ω)^4) μ) (ε : ℝ)
    (hP : ∀ᵐ ω ∂μ, |P ω| ≤ A ω*(ε^2+(D ω)^2)) :
    Integrable P μ ∧ |∫ ω, P ω ∂μ| ≤
      Real.sqrt (∫ ω, (A ω)^2 ∂μ)*(ε^2+Real.sqrt (∫ ω, (D ω)^4 ∂μ)) := by
  let Q := fun ω => (D ω)^2
  have hQi : Integrable (fun ω => (Q ω)^2) μ := by
    simpa only [Q,← pow_mul] using hD
  have hQ : MemLp Q 2 μ := (memLp_two_iff_integrable_sq (f := Q) (hDm.pow 2)).mpr hQi
  have hAQ : Integrable (fun ω => A ω*Q ω) μ :=
    memLp_one_iff_integrable.mp (hA.fun_mul hQ)
  have hAε := hA.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) |>.mul_const (ε^2)
  have hRight : Integrable (fun ω => A ω*(ε^2+Q ω)) μ := by
    exact (hAε.add hAQ).congr (ae_of_all _ (fun ω => (mul_add (A ω) (ε^2) (Q ω)).symm))
  have hPI : Integrable P μ := hRight.mono' hPm (by simpa only [Real.norm_eq_abs,Q] using hP)
  refine ⟨hPI,?_⟩
  have hA₁ := integral_mul_le_sqrt_sq_mul_sqrt_sq hA
    (memLp_const (μ := μ) (1 : ℝ)) hA₀ (ae_of_all _ (fun _ => zero_le_one))
  simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,Real.sqrt_one] at hA₁
  have hA₂ := integral_mul_le_sqrt_sq_mul_sqrt_sq hA hQ hA₀ (ae_of_all _ (fun _ => sq_nonneg _))
  simp only [Q,← pow_mul] at hA₂
  calc
    _ ≤ ∫ ω,|P ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω,A ω*(ε^2+Q ω) ∂μ := integral_mono_ae hPI.abs hRight hP
    _ = (∫ ω,A ω ∂μ)*ε^2+(∫ ω,A ω*Q ω ∂μ) := by
      simp only [mul_add,integral_add hAε hAQ,integral_mul_const]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right hA₁ (sq_nonneg _)) hA₂).trans_eq (by ring)

end DufetelleMath.MeasureTheory
