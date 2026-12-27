/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoAlgebra

/-! Scalar multiplication for the bounded-grid and finite-energy Itô integrals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- Scalar multiplication of the integrand gives the same multiplication
of the completed bounded stochastic integral. -/
theorem IsUniformGridItoIntegral.const_mul
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J) (c : ℝ) :
    d.IsUniformGridItoIntegral hT μ ℱ W (fun s ω => c*F s ω) (fun t ω => c*J t ω) := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  obtain ⟨CF,hF⟩ := hJ.integrand_bounded
  refine ⟨measurable_const.mul hJ.integrand_measurable,
    ⟨|c| *CF,fun s ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hF s ω) (abs_nonneg _)⟩,
    fun t => (hJ.integral_memLp t).const_mul c,?_⟩
  refine ⟨fun n k ω => c*H n k ω,fun n => |c| *C n,
    fun n => mul_nonneg (abs_nonneg _) (hC n),fun n k => stronglyMeasurable_const.mul (hHa n k),
    fun n k ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHb n k ω) (abs_nonneg _),?_,?_⟩
  · have h := hHe.const_mul (c^2)
    simp only [mul_zero] at h
    simpa only [uniformStepField,← mul_sub,mul_pow,integral_const_mul] using h
  · intro t
    have hS (n : ℕ) (ω : Ω) : elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
        (fun k ω => c*H n k ω) (n+1) t ω =
        c*elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω := by
      simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,mul_assoc,Finset.mul_sum]
    simp only [hS,← mul_sub,mul_pow,integral_const_mul]
    simpa only [mul_zero] using (hHl t).const_mul (c^2)

/-- Scalar multiplication commutes with finite-energy Itô integration. -/
theorem IsFiniteEnergyItoIntegral.const_mul
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT μ ℱ W F J) (c : ℝ) :
    d.IsFiniteEnergyItoIntegral hT μ ℱ W (fun s ω => c*F s ω) (fun t ω => c*J t ω) := by
  obtain ⟨Fn,Jn,hJn,hJa,hFe,hJe⟩ := hJ.approximation
  refine ⟨measurable_const.mul hJ.integrand_measurable,hJ.integrand_memLp.const_mul c,
    fun t => (hJ.integral_memLp t).const_mul c,
    fun n s ω => c*Fn n s ω,fun n t ω => c*Jn n t ω,
    fun n => (hJn n).const_mul c,fun n t => stronglyMeasurable_const.mul (hJa n t),?_,?_⟩
  · simpa only [← mul_sub,mul_pow,integral_const_mul,mul_zero] using hFe.const_mul (c^2)
  · intro t
    simpa only [← mul_sub,mul_pow,integral_const_mul,mul_zero] using (hJe t).const_mul (c^2)

end LSV.OriginalLSVCoefficientValues
