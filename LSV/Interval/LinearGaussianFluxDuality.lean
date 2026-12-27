/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearTimeGaussianRegularization
import LSV.Interval.LinearGaussianTestEquation
import LSV.SpatialGaussianTestDuality

/-! Adapted from LSV.Classical.WholeSpaceGaussianFluxDuality for a normalized linear curve. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- Convolution of each signed coefficient-law measure, not convolution
of the coefficient alone. -/
def timeGaussianFluxVector (ε : ℝ) : Fin 4→ℝ×(ℝ×ℝ)→ℝ :=
  fun i w=>spatialGaussianLawWeight (C.law w.1) (ε*(1+w.1))
    (fun y=>C.generatorCoefficientVector i (w.1,y)) w.2

theorem gaussian_generator_source_duality (H : C.Equation)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ᵐ t ∂compactTimeMeasure T,∀A : ℝ,0<A→
      (∫z,∑i : Fin 4,spatialGeneratorJet (spatialGaussianTest A φ) i z*
        C.generatorFluxVector i (t,z))=
      ∫z,∑i : Fin 4,spatialGeneratorJet φ i z*
        spatialGaussianLawWeight (C.law t) A (fun y=>C.generatorCoefficientVector i (t,y)) z := by
  have hgc:=spatialGeneratorJet_compact φ hc
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,C.density_slices] with t hi hrep
  intro A hA
  have hp (i : Fin 4) :
      Integrable (fun z=>spatialGeneratorJet φ i z*
        spatialGaussianLawWeight (C.law t) A (fun y=>C.generatorCoefficientVector i (t,y)) z) volume ∧
      Integrable (fun y=>spatialGaussianTest A (spatialGeneratorJet φ i) y*
        C.generatorCoefficientVector i (t,y)) (C.law t : Measure (ℝ×ℝ)) ∧
      (∫z,spatialGeneratorJet φ i z*
        spatialGaussianLawWeight (C.law t) A (fun y=>C.generatorCoefficientVector i (t,y)) z)=
        ∫y,spatialGaussianTest A (spatialGeneratorJet φ i) y*
          C.generatorCoefficientVector i (t,y) ∂(C.law t : Measure (ℝ×ℝ)) := by
    obtain ⟨B,hB⟩:=(spatialGeneratorJet_smooth φ hφ i).continuous.bounded_above_of_compact_support (hgc i)
    exact spatialGaussianTest_law_pairing (C.law t) A hA _
      ((C.generatorCoefficientVector_measurable H i).comp (measurable_const.prodMk measurable_id))
      (hi i) _ (spatialGeneratorJet_smooth φ hφ i).continuous.measurable B hB
  have he : (∫z,∑i : Fin 4,spatialGaussianTest A (spatialGeneratorJet φ i) z*
      C.generatorCoefficientVector i (t,z) ∂(C.law t : Measure (ℝ×ℝ)))=
      ∫z,∑i : Fin 4,spatialGeneratorJet (spatialGaussianTest A φ) i z*
        C.generatorFluxVector i (t,z) := by
    rw [hrep,integral_withDensity_ofReal volume (fun z=>C.density (t,z))
      (C.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ (fun z=>C.nonnegative (t,z)))]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp_rw [Finset.mul_sum,spatialGaussianTest_generatorJet A hA φ hφ hc,
      generatorFluxVector]
    apply Finset.sum_congr rfl
    intro i _
    change C.density (t,z)*(spatialGaussianTest A (spatialGeneratorJet φ i) z*
      C.generatorCoefficientVector i (t,z))=_
    ring
  rw [←he,integral_finsetSum _ (fun i _=>(hp i).2.1),
    integral_finsetSum _ (fun i _=>(hp i).1)]
  exact Finset.sum_congr rfl (fun i _=>(hp i).2.2.symm)

end Interval.LinearCurve
end
end LSV
