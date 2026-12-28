/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass
import Mathlib.Topology.ContinuousMap.Compact

/-! Essential bounds of compact continuous time paths. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] {T : ℝ} (hT : 0 ≤ T)

local notation "τ" => volume.restrict (Ioc 0 T)

private theorem memLp_compactTimePath_top (f : C(Icc (0 : ℝ) T,X)) :
    MemLp (fun t => f (projIcc 0 T hT t)) ⊤ τ := by
  let _ : SecondCountableTopologyEither ℝ X := secondCountableTopologyEither_of_left ℝ _
  refine memLp_top_of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖ ?_
  exact ae_of_all _ fun _ => ContinuousMap.norm_coe_le_norm f _

/-- Regard a continuous path on a compact evolution interval as a bounded
Bochner class over the time measure of the evolution. -/
noncomputable def boundedBochnerTimePath (f : C(Icc (0 : ℝ) T,X)) : Lp X ⊤ τ :=
  (memLp_compactTimePath_top hT f).toLp _

theorem boundedBochnerTimePath_ae (f : C(Icc (0 : ℝ) T,X)) :
    boundedBochnerTimePath hT f =ᵐ[τ] fun t => f (projIcc 0 T hT t) :=
  (memLp_compactTimePath_top hT f).coeFn_toLp

end DufetelleMath.Analysis
