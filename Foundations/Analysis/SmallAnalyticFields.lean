/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticBoundedFields
import Foundations.Analysis.CompleteBoundedFields

/-! Uniform smallness of analytic perturbations at all nearby markets. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace boundedFieldComplete

variable {Ω : Type} [MeasurableSpace Ω] {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "V" => boundedFieldValue

/-- A field that vanishes at the reference has arbitrarily small
analytic representatives near the reference, with the same bound at
every observation point. -/
theorem IsAnalyticBoundedField.eventually_small {p : D} {f : D → Ω → ℝ}
    (h : IsAnalyticBoundedField p f) (hz : ∀ z, f p z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 p, ∃ a : D → F, AnalyticAt ℝ a y ∧
      (∀ x z, V (a x) z = f x z) ∧ ‖a y‖ ≤ ε := by
  obtain ⟨a,ha,he⟩ := h
  have he₀ : a p = 0 := boundedField_ext fun z => (he p z).trans (hz z)
  have hn : ‖a p‖ < ε := by rwa [he₀,norm_zero]
  exact (ha.eventually_analyticAt.and (ha.continuousAt.norm.eventually
    (gt_mem_nhds hn))).mono fun y hy => ⟨a,hy.1,he,le_of_lt hy.2⟩

end DufetelleMath.Analysis
