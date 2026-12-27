/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Model.WeakSolution

/-! Weak existence and exact calibration for the positive factors of §14.1.1 and §14.2.3.
The approximations, entropy estimates, and limiting fluxes are constructed from the
coefficients and the joint initial law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LSV.PositiveFactor
noncomputable section
open Scaffold LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues

/-- Weak existence and regularity with the initial integrability used by the construction. -/
theorem positive_factor_calibrated_weak_existence_core
    (A : LocalVariance) (P : PositiveParameters) (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ) :
    ∃ S : PositiveFactorWeakSolution A P F μ I,
      PositiveSobolevRegularity A.T P.nu P.gstar S.pPhysical := by
  obtain ⟨Q, Wscalar, hWscalar, hScalarIto, hScalarScore, hMean, ⟨C⟩⟩ :=
    F.primitive_common_limit μ I
  have hInit := F.primitive_initial μ I C
  have hCal := F.primitive_calibration μ I C
  have hScalarInit : positiveScalarMarginal A Q ⟨0,le_rfl,A.T_pos.le⟩ = μ.map Prod.fst := by
    have h := hCal ⟨0,le_rfl,A.T_pos.le⟩
    rw [planarPathMarginal_of_mem A.T A.T_pos.le C.physicalLaw ⟨0,le_rfl,A.T_pos.le⟩,hInit] at h
    exact h.symm
  obtain ⟨hDrift,hCov⟩ := F.primitive_physical_budgets μ I C
  have hAdapted : StronglyAdapted (completedNatural A.T C.physicalLaw)
      (fun t (u : PositivePath A.T) => u t) := by
    have hn : StronglyAdapted (planarNaturalPathFiltration A.T) (fun t (u : PositivePath A.T) => u t) :=
      Filtration.stronglyAdapted_natural
        (fun t => (by fun_prop : Continuous (fun u : PositivePath A.T => u t)).stronglyMeasurable)
    exact fun t => (hn t).mono (le_relativeCompletedFiltration _ _ t)
  obtain ⟨W,B,U,V,hW,hB,hCorr,hU,hV,hEq⟩ := F.primitive_brownian_reconstruction μ I C
  let S : PositiveFactorWeakSolution A P F μ I := {
    scalarLaw := Q
    scalarW := Wscalar
    scalarBrownian := hWscalar
    scalarIto := hScalarIto
    scalarScore := hScalarScore
    scalarInitial := hScalarInit
    common := C
    initial := hInit
    positive_paths := C.physical_positive
    occupation_physical := C.physical_occupation
    density_measurable := physicalOccupationDensity_measurable C.measurable
    density_nonnegative := physicalOccupationDensity_nonnegative C.nonnegative
    density_integrable := physicalOccupationDensity_integrable _ C.measurable C.nonnegative C.integrable
    moment_measurable := F.originalMoment_measurable μ I C
    moment_positive := F.originalMoment_pos μ I C
    conditional := F.primitive_original_conditional μ I C
    exact_quotient := F.primitive_exact_quotient μ I C
    drift_integrable := hDrift
    covariance_integrable := hCov
    compact_problem := F.primitive_compact_problem μ I C
    calibrated := hCal
    stateAdapted := hAdapted
    priceMartingale := F.primitive_price_martingale μ I C hMean
    price_mean := fun t => C.physical_exp_moment t _ (hMean t).1 (hMean t).2
    W := W
    B := B
    U := U
    V := V
    priceBrownian := hW
    factorBrownian := hB
    correlation := hCorr
    priceIto := hU
    factorIto := hV
    original_coefficients := F.primitive_path_coefficients μ I C
    original_equations := by
      dsimp only
      filter_upwards [hEq,F.primitive_original_time_integrals μ I C] with u hu hi
      intro t
      obtain ⟨hp,hx,hy⟩ := hu t
      obtain ⟨ha,hm,hr⟩ := hi t
      refine ⟨hp,?_,?_,hr⟩
      · rw [← ha]
        exact hx
      · rw [← hm]
        exact hy
  }
  exact ⟨S, F.primitive_same_law_sobolev μ I C⟩

/-- Weak existence and exact calibration under the hypotheses of §14.1.1,
including its joint initial-law moment conditions. -/
theorem positive_factor_calibrated_weak_existence
    (A : LocalVariance) (P : PositiveParameters) (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitial P μ) :
    ∃ S : PositiveFactorWeakSolution A P F μ I.toData,
      PositiveSobolevRegularity A.T P.nu P.gstar S.pPhysical :=
  positive_factor_calibrated_weak_existence_core A P F μ I.toData

end
end LSV.PositiveFactor
