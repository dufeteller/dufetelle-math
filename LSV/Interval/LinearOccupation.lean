/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearCurve
import LSV.NarrowContinuousKernel
import LSV.ContinuousDensityProbability
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Occupation and fluxes of a linear curve

The disintegration argument follows the density kernel computation in
LSV.Classical.OriginalGlobalOccupation. The four coefficient budgets
now follow from the normalized clock, without Gaussian moments.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
namespace LSV.Interval.LinearCurve
noncomputable section

variable {T : ℝ} {hT : 0 < T} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
  (C : LinearCurve hT μ₀)

theorem occupation :
    (compactTimeMeasure T) ⊗ₘ narrowContinuousKernel C.law C.continuous =
      ((compactTimeMeasure T).prod volume).withDensity (fun w => ENNReal.ofReal (C.density w)) := by
  let K := (Kernel.const ℝ (volume : Measure (ℝ × ℝ))).withDensity
    (fun t z => ENNReal.ofReal (C.density (t,z)))
  have hm : Measurable (Function.uncurry (fun t z => ENNReal.ofReal (C.density (t,z)))) :=
    C.measurable.ennreal_ofReal
  have : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have he : narrowContinuousKernel C.law C.continuous =ᵐ[compactTimeMeasure T] K := by
    filter_upwards [C.density_slices] with t ht
    change (C.law t : Measure (ℝ × ℝ)) = K t
    unfold K
    rw [Kernel.withDensity_apply _ hm t]
    exact ht
  rw [Measure.compProd_congr he]
  unfold K
  rw [Measure.compProd_withDensity hm,Measure.compProd_const]

theorem generatorCoefficientVector_measurable (H : C.Equation) (i : Fin 4) :
    Measurable (C.generatorCoefficientVector i) := H.borel i

theorem generatorCoefficientVector_integrable_slices (H : C.Equation) :
    ∀ᵐ t ∂compactTimeMeasure T, ∀ i : Fin 4, Integrable
      (fun z => C.generatorCoefficientVector i (t,z)) (C.law t : Measure (ℝ × ℝ)) :=
  H.norm.mono fun _ ht i => (ht i).1

theorem generatorCoefficientVector_integrable_occupation (H : C.Equation) (i : Fin 4) :
    Integrable (C.generatorCoefficientVector i)
      ((compactTimeMeasure T) ⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  have hm := H.borel i
  refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
    ⟨H.norm.mono fun _ ht => (ht i).1,?_⟩
  apply Integrable.of_bound (hm.norm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := narrowContinuousKernel C.law C.continuous)).aestronglyMeasurable 1
  filter_upwards [H.norm] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (ht i).2

theorem generatorFluxVector_integrable (H : C.Equation) (i : Fin 4) :
    Integrable (C.generatorFluxVector i) ((compactTimeMeasure T).prod volume) := by
  have hi := C.generatorCoefficientVector_integrable_occupation H i
  rw [C.occupation,integrable_withDensity_iff_integrable_smul₀'
    C.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  exact hi.congr (ae_of_all _ fun w => by
    simp only [generatorFluxVector,ENNReal.toReal_ofReal (C.nonnegative w),smul_eq_mul,mul_comm])

theorem generatorFluxVector_measurable (H : C.Equation) (i : Fin 4) :
    Measurable (C.generatorFluxVector i) := (H.borel i).mul C.measurable

theorem coefficients_integrable_slices (H : C.Equation) :
    ∀ᵐ t ∂compactTimeMeasure T,
      Integrable (fun z => C.A (t,z)) (C.law t : Measure (ℝ × ℝ)) ∧
      Integrable (fun z => C.M (t,z)) (C.law t : Measure (ℝ × ℝ)) ∧
      Integrable (fun z => C.E (t,z)) (C.law t : Measure (ℝ × ℝ)) ∧
      Integrable (fun z => C.drift (t,z)) (C.law t : Measure (ℝ × ℝ)) :=
  (C.generatorCoefficientVector_integrable_slices H).mono fun _ ht =>
    ⟨ht 0,ht 1,ht 2,ht 3⟩

theorem effectiveVariance_measurable (H : C.Equation) : Measurable C.A := H.borel 0
theorem mixedCovariance_measurable (H : C.Equation) : Measurable C.M := H.borel 1
theorem factorVariance_measurable (H : C.Equation) : Measurable C.E := H.borel 2
theorem factorDrift_measurable (H : C.Equation) : Measurable C.drift := H.borel 3

end
end LSV.Interval.LinearCurve
