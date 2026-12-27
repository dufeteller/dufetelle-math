/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearCurrentAction
import DufetelleMath.MathematicalFinance.CIRLocalPivotPerturbation
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalNegativePart

/-! Analytic increments of the action for a price propagation. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Form" => (V →L[ℝ] Dual)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirJointCurrentForm hν hr j
local notation "Y" => cirPerturbedVerticalEnergyForm hν hr j false
local notation "W" => (B × B × B)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp Dual 2 τ : Type)
local notation "Act" => (U →L[ℝ] F)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "Coeff" => (ℝ → E →L[ℝ] B)
local notation "CJ" => cirJointCurrentVariation hν hr j
local notation "CY" => cirPerturbedVerticalVariation hν hr j

local notation "N" => cirEnergyNegativePart j false
local notation "Pert" => @IsCIRLocalPivotPerturbation ν rate T j false _
local notation "Linear" => HasCIRLinearCurrentAction (ν := ν) (rate := rate) (T := T) j

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Every variation uses the indicated spatial form on every slice.
The operator is analytic at the market. The spatial bound and locality
needed for propagation at this market use the same realization. -/
def HasCIRAnalyticLocalCurrent (A : ℝ → D → Form) (p : D) (δ : ℝ) : Prop :=
  ∃ X : D → Act, AnalyticAt ℝ X p ∧ (∀ y, RepresentsPivotAction (X y) (fun t => A t y)) ∧
    Pert (X p) δ

local notation "Analytic" => HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j

private theorem analytic_comp_current {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (X : E →L[ℝ] Z) {p : D} {g : D → E} (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (X ∘ g) p := (X.analyticAt (g p)).comp hg

theorem HasCIRLinearCurrentAction.analytic {A : ℝ → E → Form} {C : ℝ}
    (h : Linear A C) {p : D} {g : D → E} (hg : AnalyticAt ℝ g p)
    (hl : ∀ t (v : V), A t (g p) v (N v) = -A t (g p) (N v) (N v)) :
    Analytic (fun t y => A t (g y)) p (C*‖g p‖) := by
  refine h.2.elim fun X hX => ?_
  have ha : AnalyticAt ℝ (X ∘ g) p := @analytic_comp_current E _ _ D _ _ Act _ _ X p g hg
  refine ⟨X ∘ g,ha,fun y => (hX (g y)).2,?_⟩
  exact ⟨fun t => A t (g p),(hX (g p)).2,h.1 (g p),Eventually.of_forall hl⟩

theorem HasCIRAnalyticLocalCurrent.add {A G : ℝ → D → Form} {p : D} {δ ε : ℝ}
    (h : Analytic A p δ) (k : Analytic G p ε) :
    Analytic (fun t y => A t y+G t y) p (δ+ε) := by
  refine h.elim fun X hX => k.elim fun Z hZ => ?_
  exact ⟨fun y => X y+Z y,hX.1.add hZ.1,fun y => (hX.2.1 y).add (hZ.2.1 y),
    IsCIRLocalPivotPerturbation.add j false hX.2.2 hZ.2.2⟩

end DufetelleMath.MathematicalFinance
