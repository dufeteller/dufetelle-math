/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.PositiveFactorSpecialization

/-! Exact weak Heston–LSV calibration and global positive-time Sobolev regularity. -/

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LSV.Heston
noncomputable section

/-- Weak existence of a Heston–LSV solution with the exact quotient y/M
and the prescribed local-variance marginals. The solution retains the
original CIR dynamics and the instantaneous Brownian correlation.
The true price martingale and Sobolev regularity belong to this same solution. -/
theorem heston_calibrated_weak_existence
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ))) :
    ∃ S : HestonWeakSolution A P μ, HestonSobolevRegularity A.T P.nu S.analytic.pPhysical := by
  let I := P.positiveInitialData μ hpos hprice hpositive hinverse
  obtain ⟨S, hSobolev⟩ := LSV.PositiveFactor.positive_factor_calibrated_weak_existence_core
    A P.positiveParameters (P.positiveInput A) μ I
  obtain ⟨H, _, hDensity⟩ := heston_solution_of_positive_factor S
  refine ⟨H, ?_⟩
  rw [hDensity, hestonSobolevRegularity_iff_positive]
  simpa only [P.positiveParameters_nu, P.positiveParameters_gstar] using hSobolev

/-- The special case of a point initial law requires only positivity of
the initial variance. -/
theorem heston_calibrated_weak_existence_point
    (A : LocalVariance) (P : CIRParameters) (x₀ y₀ : ℝ) (hy₀ : 0 < y₀) :
    let μ : ProbabilityMeasure (ℝ×ℝ) := ⟨Measure.dirac (x₀,y₀),inferInstance⟩
    ∃ S : HestonWeakSolution A P μ, HestonSobolevRegularity A.T P.nu S.analytic.pPhysical := by
  intro μ
  have hp : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2 := by
    change ∀ᵐ z ∂Measure.dirac (x₀,y₀), 0 < z.2
    exact (ae_dirac_iff (measurableSet_lt measurable_const measurable_snd)).2 hy₀
  have hp₁ : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ)) := by
    change Integrable (fun z : ℝ×ℝ => Real.exp z.1) (Measure.dirac (x₀,y₀))
    exact integrable_dirac (by simp)
  have hp₂ (m : ℕ) : Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)) := by
    change Integrable (fun z : ℝ×ℝ => z.2^m) (Measure.dirac (x₀,y₀))
    exact integrable_dirac (by simp)
  have hp₃ (p : ℝ) : Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ)) := by
    change Integrable (fun z : ℝ×ℝ => z.2^(-p)) (Measure.dirac (x₀,y₀))
    exact integrable_dirac (by simp)
  exact heston_calibrated_weak_existence A P μ hp hp₁
    (fun m _ => hp₂ m) (fun p _ _ => hp₃ p)

end
end LSV.Heston
