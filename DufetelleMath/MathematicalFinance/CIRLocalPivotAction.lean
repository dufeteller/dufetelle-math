/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionEquation
import Foundations.Analysis.PivotActionTerminal
import DufetelleMath.MathematicalFinance.CIRLocalDensePivotPositivity
import DufetelleMath.MathematicalFinance.CIRLocalFormNegativePartPositivity
import DufetelleMath.MathematicalFinance.CIRMarkedActionAdjoint

/-! Positive evolution of arbitrary initial data under a local space-time action. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirActionPositiveGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirActionPositiveGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "U" => (Lp V 2 τ : Type)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "D" => (U →L[ℝ] F)

/-- A time-slice representation, its energy estimate, and locality at
the negative part. No measurability in the operator norm is assumed. -/
def IsCIRLocalPivotAction (L : D) (κ k : ℝ) : Prop :=
  ∃ A : ℝ → V →L[ℝ] Y, RepresentsPivotAction L A ∧
    (∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A t v v + k/2*‖S v‖^2) ∧
    (∀ᵐ t ∂τ, ∀ v : V, let n := cirEnergyNegativePart j heavy v
      A t v n = -A t n n)

theorem IsCIRLocalPivotAction.garding {L : D} {κ k : ℝ}
    (hl : IsCIRLocalPivotAction j heavy L κ k) : IsPivotActionGarding S L κ k :=
  hl.choose_spec.1.garding S hl.choose_spec.2.1

include hν hr in
theorem IsCIRLocalPivotAction.nonneg {L : D} {κ k : ℝ}
    (hl : IsCIRLocalPivotAction j heavy L κ k) (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    {R : H →L[ℝ] P} {X : H →L[ℝ] U} (h : IsPivotActionPropagation hT S L R X)
    (p : H) (hp : ∀ᵐ z ∂μe, 0 ≤ p z) (t : Icc (0 : ℝ) T) :
    ∀ᵐ z ∂μe, 0 ≤ R p t z := by
  have hd := denseRange_cirClosedEnergyGraph_state hν hr j heavy
  refine ae_nonneg_pivotTrace_of_denseRange S hd R ?_ ?_ p hp t
  · intro u
    refine ⟨u+cirEnergyNegativePart j heavy u,?_⟩
    rw [map_add,cirEnergyNegativePart_value]
  intro v hv s
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  have he := h.equation hl.choose_spec.1 v
  refine he.elim fun u hu => hu.elim fun w hw => ?_
  refine ae_nonneg_cirLocalForm_pivotTrace hν hr hT j heavy hl.choose hκ hk v u (R (S v))
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hl.choose_spec.2.1 hw.2.2.2.2 hl.choose_spec.2.2 ?_ s
  rw [h.1]
  exact hv

include hν hr in
theorem IsCIRLocalPivotAction.terminal_nonneg {L : D} {κ k : ℝ}
    (hl : IsCIRLocalPivotAction j heavy L κ k) (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    {Z : H →L[ℝ] H} (hz : IsPivotActionTerminal hT S L Z)
    (p : H) (hp : ∀ᵐ z ∂μe, 0 ≤ p z) :
    ∀ᵐ z ∂μe, 0 ≤ Z p z := by
  refine hz.elim fun R h => h.elim fun X hx => ?_
  rw [hx.2]
  exact IsCIRLocalPivotAction.nonneg hν hr hT j heavy hl hκ hk hx.1 p hp
    ⟨T,right_mem_Icc.mpr hT⟩

end DufetelleMath.MathematicalFinance
