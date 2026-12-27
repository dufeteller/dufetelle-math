/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticBoundedFields
import DufetelleMath.MathematicalFinance.CIRJointDirectionFieldMaps

/-! Joint perturbation jets as analytic fields on the whole factor line. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)
local notation "F" => (boundedMeasurableFields Ω : Type)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

def HasCIRJointFieldLift : Prop :=
  ∀ (p : D) (u : D → Dir), AnalyticAt ℝ u p →
    IsAnalyticBoundedField p (fun y (r : Ω) => V (u y) r.1 r.2) ∧
    IsAnalyticBoundedField p (fun y (r : Ω) => deriv (fun x => V (u y) r.1 (x,r.2.2)) r.2.1)

include T s D iG iS in
theorem cirAnalyticJointFields : HasCIRJointFieldLift (D := D) (s := s) (T := T) := by
  intro p u hu
  have maps := exists_cirJointDirectionFieldMaps (T := T) (s := s)
  let A := maps.choose
  let B := maps.choose_spec.choose
  have he := maps.choose_spec.choose_spec.2.2
  refine ⟨IsAnalyticBoundedField.of_linear A
    (v := fun q r => V q r.1 r.2) (fun q r => (he q r.1 r.2).1) hu,?_⟩
  exact IsAnalyticBoundedField.of_linear B
    (v := fun q r => deriv (fun x => V q r.1 (x,r.2.2)) r.2.1)
    (fun q r => (he q r.1 r.2).2) hu

end DufetelleMath.MathematicalFinance
