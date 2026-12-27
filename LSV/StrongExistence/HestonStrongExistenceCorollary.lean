/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PositiveProfileStrongExistence
import LSV.Heston.Model.PositiveFactorSpecialization

/-! Heston is a specialization of the general positive strong
realization theorem on the same selected physical law. -/

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

namespace LSV.Heston

open LSV.PositiveFactor LSV.PositiveFactor.Scaffold

/-- The strong realization of the general positive law specializes to
Heston, with the original initial data and the same physical path law.
The Heston density and its original regularity range are retained. -/
theorem heston_calibrated_strong_realization
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2^m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2^(-p)) (μ : Measure (ℝ × ℝ))) :
    let I := P.positiveInitialData μ hpos hprice hpositive hinverse
    ∃ S : PositiveFactorWeakSolution A P.positiveParameters (P.positiveInput A) μ I,
      ∃ H : HestonWeakSolution A P μ,
        HestonSobolevRegularity A.T P.nu H.analytic.pPhysical ∧
        ∃ Q : ((P.positiveInput A).coefficients 0).SpecifiedCanonicalFactorFirstWeakLaw
            A.T_pos.le S.factorFirstCoefficients,
          Q.pathLaw = H.analytic.P ∧ Q.HasStrongRealization (hT := A.T_pos) ∧
            Q.HasPathwiseUniquenessIn (hT := A.T_pos) (Ioi 0) := by
  intro I
  obtain ⟨S,hS,Q,hQ,hStrong,hUnique⟩ := positive_factor_calibrated_strong_realization_core
    A P.positiveParameters (P.positiveInput A) μ I (fun _ _ _ =>
      ⟨0,le_rfl,fun _ _ _ _ _ _ _ => by simp [CIRParameters.positiveInput]⟩)
  obtain ⟨H,hLaw,hDensity⟩ := heston_solution_of_positive_factor S
  refine ⟨S,H,?_,Q,hQ.trans hLaw.symm,hStrong,hUnique⟩
  rw [hDensity,hestonSobolevRegularity_iff_positive]
  simpa only [P.positiveParameters_nu,P.positiveParameters_gstar] using hS

end LSV.Heston
