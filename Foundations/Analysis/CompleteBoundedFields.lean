/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedMeasurableFields
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Completeness of bounded measurable fields in the pointwise supremum norm. -/

open Filter MeasureTheory Set
open scoped Topology
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {Ω : Type} [MeasurableSpace Ω]
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "B" => (lp (fun _ : Ω => ℝ) ⊤ : Type)

/-- The supremum norm controls every point evaluation. The pointwise
limit of each convergent sequence therefore preserves measurability. -/
theorem isClosed_boundedMeasurableFields (Ω : Type) [MeasurableSpace Ω] :
    IsClosed (boundedMeasurableFields Ω : Set (lp (fun _ : Ω => ℝ) ⊤)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  have hm (n : ℕ) : Measurable (fun z => f n z) := hf n
  refine measurable_of_tendsto_metrizable' atTop hm (tendsto_pi_nhds.mpr ?_)
  intro z
  exact ((lp.lipschitzWith_one_eval (E := fun _ : Ω => ℝ) ⊤ z).continuous.tendsto g).comp hg

noncomputable local instance boundedFieldComplete : CompleteSpace F :=
  (isClosed_boundedMeasurableFields Ω).completeSpace_coe

end DufetelleMath.Analysis
