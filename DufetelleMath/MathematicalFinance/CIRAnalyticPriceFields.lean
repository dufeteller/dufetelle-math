/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticBoundedFields
import DufetelleMath.MathematicalFinance.CIRScalarFrozenData

/-! Price profiles and their first derivative as analytic bounded fields. -/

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

variable {T : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)
local notation "F" => (boundedMeasurableFields Ω : Type)

theorem cirAnalyticPriceFields_of_eval {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X →ₗ[ℝ] (U → ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ z t, ContDiff ℝ 1 (fun x => E z (t,x)))
    (hm : ∀ z, Measurable (E z))
    (hd : ∀ z, Measurable (fun r : U => deriv (fun x => E z (r.1,x)) r.2))
    (hb : ∀ z t x, ‖E z (t,x)‖ ≤ K*‖z‖ ∧
      ‖deriv (fun y => E z (t,y)) x‖ ≤ K*‖z‖)
    {p : D} (w : D → X) (hw : AnalyticAt ℝ w p) :
    IsAnalyticBoundedField p (fun y (r : Ω) => E (w y) (r.1,r.2.1)) ∧
    IsAnalyticBoundedField p (fun y (r : Ω) => deriv (fun x => E (w y) (r.1,x)) r.2.1) := by
  let v (z : X) (r : Ω) := E z (r.1,r.2.1)
  let d (z : X) (r : Ω) := deriv (fun x => E z (r.1,x)) r.2.1
  have hπ : Measurable (fun r : Ω => (r.1,r.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hl (r : Ω) : IsLinearMap ℝ (fun z => v z r) :=
    ⟨fun z u => congrFun (E.map_add z u) _,fun a z => congrFun (E.map_smul a z) _⟩
  have hdl (r : Ω) : IsLinearMap ℝ (fun z => d z r) := by
    constructor
    · intro z u
      unfold d
      rw [E.map_add]
      exact deriv_fun_add ((hc z r.1).differentiable (by simp) _)
        ((hc u r.1).differentiable (by simp) _)
    · intro a z
      unfold d
      rw [E.map_smul]
      exact deriv_const_mul a ((hc z r.1).differentiable (by simp) _)
  obtain ⟨A,_,hA⟩ := exists_boundedFieldMap v (fun z => (hm z).comp hπ) hl hK
    (fun z r => (hb z r.1 r.2.1).1)
  obtain ⟨B,_,hB⟩ := exists_boundedFieldMap d (fun z => (hd z).comp hπ) hdl hK
    (fun z r => (hb z r.1 r.2.1).2)
  exact ⟨IsAnalyticBoundedField.of_linear A (v := v) hA hw,
    IsAnalyticBoundedField.of_linear B (v := d) hB hw⟩

end DufetelleMath.MathematicalFinance
