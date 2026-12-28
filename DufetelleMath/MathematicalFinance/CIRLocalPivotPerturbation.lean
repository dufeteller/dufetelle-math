/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalPivotAction
import Foundations.Analysis.AffinePivotFamily
import Foundations.Analysis.GardingFormPerturbation

/-! Stability of a local time action under a bounded local perturbation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirActionPositiveGraphGroup cirActionPositiveGraphSpace

variable {ν rate T : ℝ} (j : ℝ) (heavy : Bool)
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

local notation "N" => cirEnergyNegativePart j heavy
local notation "Form" => (V →L[ℝ] Y)

/-- The norm bound is on the spatial form before integrating in time.
No measurability for the operator norm of the slices is required. -/
def IsCIRLocalPivotPerturbation (L : D) (δ : ℝ) : Prop :=
  ∃ A : ℝ → Form, RepresentsPivotAction L A ∧ (∀ᵐ t ∂τ, ‖A t‖ ≤ δ) ∧
    ∀ᵐ t ∂τ, ∀ v : V, A t v (N v) = -A t (N v) (N v)

private theorem local_sum (A B₀ : Form) (u v : V)
    (ha : A u v = -A v v) (hb : B₀ u v = -B₀ v v) :
    (A + B₀) u v = -(A + B₀) v v := by
  change A u v + B₀ u v = -(A v v + B₀ v v)
  rw [ha,hb,neg_add]

theorem IsCIRLocalPivotPerturbation.add {L M : D} {δ ε : ℝ}
    (h : IsCIRLocalPivotPerturbation j heavy L δ)
    (g : IsCIRLocalPivotPerturbation j heavy M ε) :
    IsCIRLocalPivotPerturbation j heavy (L+M) (δ+ε) := by
  obtain ⟨A,hA,hb,hl⟩ := h
  obtain ⟨G,hG,hc,hk⟩ := g
  refine ⟨fun t => A t+G t,hA.add hG,?_,?_⟩
  · exact (hb.and hc).mono fun t ht => (norm_add_le (A t) (G t)).trans (add_le_add ht.1 ht.2)
  exact (hl.and hk).mono fun t ht v => local_sum j heavy (A t) (G t) v (N v) (ht.1 v) (ht.2 v)

theorem IsCIRLocalPivotAction.perturb {L M : D} {κ k δ : ℝ}
    (h : IsCIRLocalPivotAction j heavy L κ k)
    (g : IsCIRLocalPivotPerturbation j heavy M δ) :
    IsCIRLocalPivotAction j heavy (L+M) (κ-δ) k := by
  obtain ⟨A,hA,hb,hl⟩ := h
  obtain ⟨G,hG,hc,hk⟩ := g
  refine ⟨fun t => A t+G t,hA.add hG,?_,?_⟩
  · refine (hb.and hc).mono fun t ht => ?_
    apply garding_of_spatialForm_perturbation S (A t) (A t+G t) ht.1
    exact (congrArg norm (add_sub_cancel_left (A t) (G t))).le.trans ht.2
  exact (hl.and hk).mono fun t ht v => local_sum j heavy (A t) (G t) v (N v) (ht.1 v) (ht.2 v)

end DufetelleMath.MathematicalFinance
