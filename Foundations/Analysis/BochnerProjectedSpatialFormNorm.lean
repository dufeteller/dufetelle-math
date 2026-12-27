/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerProjectedSpatialForm
import Foundations.Analysis.ZeroTraceSpatialClassNorm

/-! Norms of projected spatial form classes and of their affine evolution. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Precomposition of a bounded form class has the uniform norm of the
underlying state map as its upper bound. -/
theorem norm_bochnerFormPrecompose_le {X Y α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace α] {μ : Measure α} (D : X →L[ℝ] X) :
    ‖bochnerFormPrecompose (Y := Y) (μ := μ) D‖ ≤ ‖D‖ := by
  let M := (ContinuousLinearMap.compL ℝ X X Y).flip D
  have hM : ‖M‖ ≤ ‖D‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (x.opNorm_comp_le D).trans_eq (mul_comm _ _)
  change ‖M.compLpL ⊤ μ‖ ≤ _
  exact M.norm_compLpL_le.trans hM

/-- The zero-trace evolution has the sum of the time-derivative and
essential spatial bounds in the supremum graph norm. -/
theorem norm_zeroTraceEvolutionOfClass_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (J : X →L[ℝ] X →L[ℝ] ℝ) (A : Lp (X →L[ℝ] X →L[ℝ] ℝ) ⊤ (volume.restrict (Ioc 0 T))) :
    ‖zeroTraceEvolutionOfClass J A‖ ≤ 1+‖A‖ := by
  have hSpatial := norm_zeroTraceEvolutionSpatialClassMap_le J A
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖x.val.2+zeroTraceEvolutionSpatialClassMap J A x‖ ≤ _
  have h₀ : ‖x.val.2‖ ≤ ‖x‖ := norm_snd_le x.val
  have h₁ := (zeroTraceEvolutionSpatialClassMap J A).le_of_opNorm_le hSpatial x
  exact (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

end DufetelleMath.Analysis
