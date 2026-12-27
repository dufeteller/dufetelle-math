/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentEvolution
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

theorem curve_factor_exponential_moment
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT lam hlam μ) (hlampos : 0 < lam)
    (hi : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2 ^ 2)) (μ : Measure (ℝ × ℝ)))
    (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 d.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (c * z.2)) (Q.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (c * z.2) ∂(Q.law t : Measure (ℝ × ℝ))) ≤ B := by
  obtain ⟨k, B, hk, hB, h⟩ := Q.uniform_factor_gaussian_moment hlampos hi
  let C := Real.exp (c ^ 2 / (4 * k))
  refine ⟨C * B, mul_nonneg (Real.exp_pos _).le hB, ?_⟩
  intro t ht
  obtain ⟨hGi, hGB⟩ := h t ht
  have hdom (z : ℝ × ℝ) : Real.exp (c * z.2) ≤ C * Real.exp (k * z.2 ^ 2) := by
    rw [show C * Real.exp (k * z.2 ^ 2) = Real.exp (k * z.2 ^ 2 + c ^ 2 / (4 * k)) by
      simp [C, Real.exp_add, mul_comm]]
    exact Real.exp_le_exp.mpr (linear_gaussian_exponent c z.2 k hk)
  have hc : Integrable (fun z : ℝ × ℝ => C * Real.exp (k * z.2 ^ 2))
      (Q.law t : Measure (ℝ × ℝ)) := hGi.const_mul C
  have hci : Integrable (fun z : ℝ × ℝ => Real.exp (c * z.2)) (Q.law t : Measure (ℝ × ℝ)) := by
    apply hc.mono' (by fun_prop)
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hdom z)
  refine ⟨hci, (integral_mono hci hc hdom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hGB (Real.exp_pos _).le

/-- The same fixed-index envelope on the exact occupation measure. -/
theorem curve_factor_exponential_occupation
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT lam hlam μ) (hlampos : 0 < lam)
    (hi : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2 ^ 2)) (μ : Measure (ℝ × ℝ)))
    (c : ℝ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2))
      ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel Q.law Q.continuous) := by
  obtain ⟨B, hB, h⟩ := curve_factor_exponential_moment Q hlampos hi c
  let K := narrowContinuousKernel Q.law Q.continuous
  let F := fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  refine (Measure.integrable_compProd_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := d.T))]
      with t ht
    exact (h t ht).1
  · have hm : Measurable (fun t => ∫ z, ‖F (t,z)‖ ∂(K t)) :=
      hF.norm.stronglyMeasurable.integral_kernel_prod_right'.measurable
    refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := d.T))]
      with t ht
    change ‖∫ z, ‖Real.exp (c * z.2)‖ ∂(Q.law t : Measure (ℝ × ℝ))‖ ≤ B
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [abs_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
    exact (h t ht).2


end
end LSV.PositiveFactor.Scaffold
