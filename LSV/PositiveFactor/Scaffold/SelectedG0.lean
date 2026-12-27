/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.CalibratedLaws

/-! Select one genuine G0 package per outer index. The coefficient values
and directional weak derivatives must first be constructed from P1–P4.
This wrapper does not assume a solution, curve, moment budget or limit. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

structure SelectedG0 (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) where
  curve : d.WholeSpaceDensityCurve hT 1 (by norm_num) (clippedInitialLaw μ n)
  fluxes : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes curve
  sde : curve.OriginalSDEPathLaw fluxes
  conclusions : curve.CalibratedSDEConclusions fluxes sde

/-- The factor clamp preserves the initial price marginal exactly. -/
theorem positive_clipped_price_integrable
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => Real.exp z.1)
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by
  let I := initial_log_approximation μ hpos
  have hmap : Integrable Real.exp (μ.map Prod.fst : Measure ℝ) :=
    (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
      measurable_fst.aemeasurable).2 hprice
  rw [← I.price n, I.actual n] at hmap
  exact (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
    measurable_fst.aemeasurable).1 hmap

theorem positive_clipped_gaussian
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by
  let I := initial_log_approximation μ hpos
  have h := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at h
  simpa only [mul_one] using h

/-- Instantiate G0 with the unchanged local variance and a general factor. -/
theorem exists_selected_G0 (A : LocalVariance) (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (horizon : d.T = A.T) (ha : d.a = A.a)
    (hDer : d.ClassicalSourceDerivatives)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) (n : ℕ) :
    Nonempty (SelectedG0 d hT μ n) := by
  obtain ⟨C,H,S,hS⟩ := d.original_calibrated_weak_existence hT 1 (by norm_num)
    (clippedInitialLaw μ n) (positive_clipped_gaussian μ hpos n)
    (positive_clipped_price_integrable μ hpos hprice n) hDer A.K A.K_nonneg A.D A.DD
    A.measurable_D A.measurable_DD (by simpa only [horizon] using A.derivative_bounds)
    (by simpa only [horizon,ha] using A.weak)
    (by simpa only [horizon,ha] using A.continuous_a)
  exact ⟨⟨C,H,S,hS⟩⟩

/-- Do not choose the curve, fluxes and stochastic law independently. -/
def selected_G0_family (A : LocalVariance) (d : ℕ → OriginalLSVCoefficientValues)
    (hT : ∀ n, 0 < (d n).T) (horizon : ∀ n, (d n).T = A.T)
    (ha : ∀ n, (d n).a = A.a) (hDer : ∀ n, (d n).ClassicalSourceDerivatives)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) :
    ∀ n, SelectedG0 (d n) (hT n) μ n :=
  fun n => Classical.choice (exists_selected_G0 A (d n) (hT n) (horizon n) (ha n)
    (hDer n) μ hpos hprice n)

end
end LSV.PositiveFactor.Scaffold
