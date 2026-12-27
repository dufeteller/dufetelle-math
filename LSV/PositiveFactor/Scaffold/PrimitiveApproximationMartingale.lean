/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveModelBudgets

/-! actual G0 observations, not a second approximation family. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
variable (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
variable {q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ}

/-- Use the genuine original path generator, including outside the time
cylinder; only its identification with the physical flux is restricted. -/
def PositiveInput.approxLogField (n : ℕ) : PlanarCoefficientField :=
  let G := F.selected μ I F.sourceDerivatives n
  G.curve.originalPathField G.fluxes

def PositiveInput.approxPhysicalTestGenerator (n : ℕ) (φ : ℝ × ℝ → ℝ) : PositiveSpaceTime → ℝ :=
  (F.approxLogField μ I n).generator (physicalTestPullback φ)

theorem PositiveInput.approx_occupation (n : ℕ) :
    positivePathOccupation A.T A.T_pos.le (positiveSelectedPathLaw (F.selected μ I F.sourceDerivatives n)) =
      (positiveCylinder A.T).withDensity (fun w => ENNReal.ofReal (F.outerDensity μ I n w)) :=
  (F.selected μ I F.sourceDerivatives n).sde.covarianceLaw.occupation

/-- General version of regularized_physical_generator_pullback. No
coefficient is differentiated. Eta need not be positive outside [0,T]. -/
theorem PositiveInput.approx_generator_identification (n : ℕ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 A.T) :
    F.approxPhysicalTestGenerator μ I n φ w =
      positiveGenerator (F.outerPrice μ I n) (F.outerFactor n)
        (fun w => F.logRho w*Real.sqrt (F.outerPrice μ I n w)*Real.sqrt (F.outerFactor n w))
        F.physicalDriftOnLog φ w := by
  let G := F.selected μ I F.sourceDerivatives n
  let v := F.outerPrice μ I n w
  let y := Real.exp w.2.2
  let η := F.logEta n (w.1,w.2.2)
  have hy : 0 < y := Real.exp_pos _
  have hη : 0 < η := (F.logEta_bounds n w.1 ht w.2.2).1
  change (G.curve.originalPathField G.fluxes).generator (physicalTestPullback φ) w = _
  rw [G.curve.originalPathField_generator_eq G.fluxes,wholeSpaceGenerator,
    physicalTestPullback_partialX φ hφ,
    physicalTestPullback_partialX _ (smooth_partialX φ hφ),
    physicalTestPullback_partialY _ (smooth_partialX φ hφ),
    physicalTestPullback_partialYY φ hφ,physicalTestPullback_partialY φ hφ]
  have hB : F.outerFactor n w = η^2*y^2 := F.outerFactor_eq n w
  have hroot : Real.sqrt (F.outerFactor n w) = η*y := by
    rw [hB,← mul_pow,Real.sqrt_sq (mul_nonneg hη.le hy.le)]
  dsimp only [positiveGenerator]
  rw [hroot,hB]
  change v * _ / 2 + (F.logRho w*η*Real.sqrt v)*_ + η^2*_ / 2 +
    (F.physicalDriftOnLog w/y-η^2/2)*_ = _
  -- Expand the pullback of the test jets; the correction in b cancels.
  simp only [physicalTestPullback]
  field_simp [hy.ne'] <;> ring

/-- Integrability of the five generator coordinates on the actual path
occupation. This is the same kernel congruence as the Heston proof. -/
theorem PositiveInput.approx_generator_integrable (n : ℕ) (i : Fin 5) :
    Integrable ((F.approxLogField μ I n).generatorVector i)
      (occupation A.T A.T_pos.le (positiveSelectedPathLaw (F.selected μ I F.sourceDerivatives n))) := by
  let G := F.selected μ I F.sourceDerivatives n
  let Q := positiveSelectedPathLaw G
  let c := G.curve.originalPathField G.fluxes
  have hk : narrowContinuousKernel (planarPathMarginal A.T A.T_pos.le Q)
      (planarPathMarginal_continuous A.T A.T_pos.le Q) =ᵐ[compactTimeMeasure A.T]
        narrowContinuousKernel G.curve.law G.curve.continuous := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))] with r hr
    exact congrArg (fun law : ProbabilityMeasure (ℝ × ℝ) => (law : Measure (ℝ × ℝ)))
      (G.sde.covarianceLaw.marginals ⟨r,hr⟩)
  change Integrable (c.generatorVector i) (occupation A.T A.T_pos.le Q)
  unfold occupation
  rw [Measure.compProd_congr hk]
  have h := G.curve.generatorCoefficientVector_integrable_occupation G.fluxes
  fin_cases i
  · exact (h 0).neg.div_const 2
  · exact h 3
  · exact (h 0).div_const 2
  · exact h 1
  · exact (h 2).div_const 2

/-- The noncompact log pullback of a physical compact test is handled by
bounded-jet localization, rather than a false compact-support claim. -/
theorem PositiveInput.approx_physical_observation (n : ℕ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (s t : Icc (0 : ℝ) A.T) (hst : s ≤ t) (J : PositivePath A.T →ᵇℝ) (hJ : PlanarPathPast s J) :
    (∫ u, J (physicalPath u)*(φ (physicalPath u t)-φ (physicalPath u s)-
      planarPathCoefficientIntegral (F.approxPhysicalTestGenerator μ I n φ) A.T A.T_pos.le t u+
      planarPathCoefficientIntegral (F.approxPhysicalTestGenerator μ I n φ) A.T A.T_pos.le s u)
      ∂(positiveSelectedPathLaw (F.selected μ I F.sourceDerivatives n) : Measure (PositivePath A.T))) = 0 := by
  let G := F.selected μ I F.sourceDerivatives n
  exact positive_approximation_observation A.T A.T_pos.le (positiveSelectedPathLaw G)
    (F.approxLogField μ I n) (F.approx_generator_integrable μ I n)
    G.sde.covarianceLaw.generator_martingales φ hφ hc
    (F.approxPhysicalTestGenerator μ I n φ) rfl s t hst J hJ

/-- Strong flux for the true approximation generator, with equality only
a.e. on the reference cylinder. -/
theorem PositiveInput.primitive_actual_generator_flux (C : PrimitiveCommon F μ I q)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    FluxConvergesL1 A.T (fun n w => F.approxPhysicalTestGenerator μ I (C.index n) φ w*
      F.outerDensity μ I (C.index n) w)
      (fun w => (F.targetField μ I C).generator φ (spaceTimeExp w)*C.density w) := by
  apply positive_flux_congr (F.primitive_target_generator_flux μ I C φ hφ hc) Filter.EventuallyEq.rfl
  intro n
  filter_upwards [positive_cylinder_time A.T] with w hw
  rw [F.approx_generator_identification μ I (C.index n) φ hφ w hw]

/-- The compact martingale problem on the one common physical law. -/
theorem PositiveInput.primitive_compact_problem (C : PrimitiveCommon F μ I q)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Martingale ((F.targetField μ I C).pathGeneratorCompensated φ A.T A.T_pos.le)
      (planarNaturalPathFiltration A.T) (C.physicalLaw : Measure (PositivePath A.T)) := by
  obtain ⟨hD,hC⟩ := F.primitive_physical_budgets μ I C
  let G := F.selected μ I F.sourceDerivatives
  exact positive_limit_compact_problem C (F.targetField μ I C) hD hC
    (fun n => (G (C.index n)).curve.measurable)
    (fun n => (G (C.index n)).curve.nonnegative)
    (fun n => (G (C.index n)).curve.integrable)
    (fun n => F.approx_occupation μ I (C.index n)) φ hφ hc
    (fun n => F.approxPhysicalTestGenerator μ I (C.index n) φ)
    (fun n => (F.approxLogField μ I (C.index n)).generator_measurable _ (physicalTestPullback_smooth φ hφ))
    (F.primitive_actual_generator_flux μ I C φ hφ hc)
    (fun n => F.approx_physical_observation μ I (C.index n) φ hφ hc)

end
end LSV.PositiveFactor.Scaffold
