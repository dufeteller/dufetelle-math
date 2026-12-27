/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedMeasurableFields
import Mathlib.Analysis.Analytic.Constructions

/-! Pointwise algebra of analytic families of bounded measurable representatives. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {Ω : Type} [MeasurableSpace Ω] {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "V" => boundedFieldValue

/-- Analytic dependence in the uniform norm with representatives prescribed
at every observation point. -/
def IsAnalyticBoundedField (p : D) (f : D → Ω → ℝ) : Prop :=
  ∃ g : D → F, AnalyticAt ℝ g p ∧ ∀ x z, V (g x) z = f x z

variable {p : D} {f g : D → Ω → ℝ}

theorem IsAnalyticBoundedField.add (h : IsAnalyticBoundedField p f)
    (k : IsAnalyticBoundedField p g) :
    IsAnalyticBoundedField p (fun x z => f x z + g x z) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  exact ⟨fun x => a x + b x,ha.add hb,fun x z => congrArg₂ (· + ·) (ea x z) (eb x z)⟩

theorem IsAnalyticBoundedField.mul (h : IsAnalyticBoundedField p f)
    (k : IsAnalyticBoundedField p g) :
    IsAnalyticBoundedField p (fun x z => f x z * g x z) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  exact ⟨fun x => a x * b x,ha.mul hb,fun x z => congrArg₂ (· * ·) (ea x z) (eb x z)⟩

theorem IsAnalyticBoundedField.const (p : D) (a : ℝ) :
    IsAnalyticBoundedField p (fun (_ : D) (_ : Ω) => a) := by
  exact ⟨fun _ => algebraMap ℝ F a,analyticAt_const,fun _ _ => rfl⟩

theorem IsAnalyticBoundedField.fixed (p : D) (f : Ω → ℝ)
    (hm : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ z, ‖f z‖ ≤ K) :
    IsAnalyticBoundedField p (fun _ => f) := by
  obtain ⟨a,_,he⟩ := exists_boundedField f hm hK hb
  exact ⟨fun _ => a,analyticAt_const,fun _ => he⟩

theorem IsAnalyticBoundedField.of_linear (a : E →L[ℝ] F) {v : E → Ω → ℝ}
    (he : ∀ x z, V (a x) z = v x z) {w : D → E} (hw : AnalyticAt ℝ w p) :
    IsAnalyticBoundedField p (fun x => v (w x)) :=
  ⟨a ∘ w,(a.analyticAt (w p)).comp hw,fun x => he (w x)⟩

end DufetelleMath.Analysis
