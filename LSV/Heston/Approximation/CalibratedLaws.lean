/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.Coefficients
import LSV.Heston.Approximation.InitialLaw
import LSV.Classical.OriginalCalibratedWeakExistence

/-! Selection of the G0 approximants for Heston–LSV. The curve, its internal
periodic subsequence, the generator fluxes and the path law belong to one
application of the existing G0 theorem at each outer index. -/

open MeasureTheory

set_option autoImplicit false

namespace LSV.Heston
noncomputable section

/-- A fixed-index G0 witness. Its curve retains the subsequence of periodic
approximations and the exact occupation identity for the same density. -/
structure G0Approximation
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) where
  curve : (regularized_coefficients A P n).WholeSpaceDensityCurve
    A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
  fluxes : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes curve
  sde : curve.OriginalSDEPathLaw fluxes
  conclusions : curve.CalibratedSDEConclusions fluxes sde

private theorem clipped_initial_price_integrable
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

private theorem exists_g0_approximation
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) (n : ℕ) :
    Nonempty (G0Approximation A P μ n) := by
  let I := initial_log_approximation μ hpos
  have hi := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hi
  have hg : Integrable (fun z : ℝ × ℝ => Real.exp (2 * 1 * z.2 ^ 2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by
    simpa only [mul_one] using hi
  obtain ⟨C, H, S, hS⟩ :=
    (regularized_coefficients A P n).original_calibrated_weak_existence
      A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) hg
      (clipped_initial_price_integrable μ hpos hprice n)
      (regularized_source_derivatives A P n) A.K A.K_nonneg A.D A.DD
      A.measurable_D A.measurable_DD A.derivative_bounds A.weak A.continuous_a
  exact ⟨⟨C, H, S, hS⟩⟩

/-- Choose one solution per regularisation index. The physical initial law is
only required to satisfy positivity and the original first price moment here. -/
def g0_approximation_family (A : LocalVariance) (P : CIRParameters)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) :
    ∀ n : ℕ, G0Approximation A P μ n :=
  fun n => Classical.choice (exists_g0_approximation A P μ hpos hprice n)

end
end LSV.Heston
