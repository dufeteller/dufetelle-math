/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedFieldObservation
import DufetelleMath.MathematicalFinance.CIRJointCurrentAction

/-! Reading a time-dependent coefficient at a measurable selection of dates. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {ν rate T₀ : ℝ} (j : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "V" => boundedFieldValue

/-- A common bounded field yields the correct spatial class at every
selected time, including repetitions and endpoints. -/
theorem exists_cirCurrentFieldMap (θ : ℝ → Θ) (hθ : Measurable θ)
    (a : E →L[ℝ] F) (ha : ∀ x, ‖a x‖ ≤ ‖x‖) :
    ∃ A : ℝ → E →L[ℝ] B, (∀ x, Field (fun t => A t x)) ∧
      (∀ t x, ‖A t x‖ ≤ ‖x‖) ∧ ∀ t x, ∀ᵐ z ∂μ, A t x z = V (a x) (θ t,z) := by
  choose L hL using fun t => exists_boundedFieldObservation μ (fun z => (θ t,z))
    (measurable_const.prodMk measurable_id)
  let A := fun t => (L t).comp a
  refine ⟨A,?_,fun t x => ((hL t (a x)).1).trans (ha x),fun t x => (hL t (a x)).2⟩
  intro x
  exact ⟨fun z => V (a x) (θ z.1,z.2),
    (boundedFieldValue_measurable (a x)).comp ((hθ.comp measurable_fst).prodMk measurable_snd),
    fun t => (hL t (a x)).2⟩

end DufetelleMath.MathematicalFinance
