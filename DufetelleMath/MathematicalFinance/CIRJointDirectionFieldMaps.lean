/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedMeasurableFields
import DufetelleMath.MathematicalFinance.CIRJointDirectionRead

/-! Reading joint variance jets in the algebra of bounded measurable fields. -/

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

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

/-- Both price coordinates are read pointwise by contractions. -/
theorem exists_cirJointDirectionFieldMaps :
    ∃ A B : D →L[ℝ] F, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ ∀ p t z,
      boundedFieldValue (A p) (t,z) = V p t z ∧
      boundedFieldValue (B p) (t,z) = deriv (fun x => V p t (x,z.2)) z.1 := by
  obtain ⟨A,hA,hv⟩ := exists_boundedFieldMap (fun p : D => fun r : Ω => V p r.1 r.2)
    cirJointVarianceValue_jointlyMeasurable
    (fun r => cirJointVarianceValue_linear r.1 r.2) zero_le_one
    (fun p r => (cirJointVarianceValue_bound p r.1 r.2).trans_eq (one_mul _).symm)
  obtain ⟨B,hB,hd⟩ := exists_boundedFieldMap
    (fun p : D => fun r : Ω => deriv (fun x => V p r.1 (x,r.2.2)) r.2.1)
    cirJointVarianceDx_jointlyMeasurable
    (fun r => cirJointVarianceDx_linear r.1 r.2) zero_le_one
    (fun p r => (cirJointVarianceDx_bound p r.1 r.2).trans_eq (one_mul _).symm)
  exact ⟨A,B,hA,hB,fun p t z => ⟨hv p (t,z),hd p (t,z)⟩⟩

end DufetelleMath.MathematicalFinance
