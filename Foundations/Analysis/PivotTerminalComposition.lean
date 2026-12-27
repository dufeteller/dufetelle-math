/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionRestriction
import Foundations.Analysis.PivotActionTerminal

/-! Composition and uniqueness of the terminal operators of a time-dependent action. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T s D : ℝ} {S : V →L[ℝ] H}

local notation "τ[" t "]" => volume.restrict (Ioc (0 : ℝ) t)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "U[" t "]" => (Lp V 2 τ[t] : Type _)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp Y 2 τ[t] : Type _))
local notation "P[" t "]" => C(Icc (0 : ℝ) t,H)

/-- The terminal value of a shorter problem is the original trace
at its right endpoint when it starts from the original left trace. -/
theorem IsPivotActionPropagation.restart_terminal {hT : 0 ≤ T} {hD : 0 ≤ D}
    {L : B[T]} {R : H →L[ℝ] P[T]} {X : H →L[ℝ] U[T]} {L' : B[D]} {Z : H →L[ℝ] H}
    {a a' : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionPropagation hT S L R X) (h' : IsPivotActionTerminal hD S L' Z)
    (ha : RepresentsPivotAction L a) (ha' : RepresentsPivotAction L' a')
    (hs : 0 ≤ s) (he : s+D ≤ T) (heq : ∀ᵐ t ∂τ[D], a' t = a (s+t)) (p : H) :
    Z (R p ⟨s,hs,(le_add_of_nonneg_right hD).trans he⟩) = R p ⟨s+D,add_nonneg hs hD,he⟩ := by
  obtain ⟨R',X',hr,rfl⟩ := h'
  exact h.restrict hr ha ha' hs he heq p ⟨D,hD,le_rfl⟩

theorem IsPivotActionPropagation.initial_terminal {hT : 0 ≤ T} {hD : 0 ≤ D}
    {L : B[T]} {R : H →L[ℝ] P[T]} {X : H →L[ℝ] U[T]} {L' : B[D]} {Z : H →L[ℝ] H}
    {a a' : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionPropagation hT S L R X) (h' : IsPivotActionTerminal hD S L' Z)
    (ha : RepresentsPivotAction L a) (ha' : RepresentsPivotAction L' a')
    (he : D ≤ T) (heq : ∀ᵐ t ∂τ[D], a' t = a t) (p : H) :
    Z p = R p ⟨D,hD,he⟩ := by
  have hx := h.restart_terminal h' ha ha' (le_refl 0) ((zero_add D).trans_le he)
    (heq.mono fun t ht => ht.trans (congrArg a (zero_add t).symm)) p
  rw [h.1 p] at hx
  exact hx.trans (congrArg (R p) (Subtype.ext (zero_add D)))

/-- The state operator does not depend on the representative of the
form or on the variational realization used to compute it. -/
theorem IsPivotActionTerminal.unique {hT : 0 ≤ T} {L L' : B[T]} {Z Z' : H →L[ℝ] H}
    {a a' : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionTerminal hT S L Z) (h' : IsPivotActionTerminal hT S L' Z')
    (ha : RepresentsPivotAction L a) (ha' : RepresentsPivotAction L' a')
    (heq : ∀ᵐ t ∂τ[T], a' t = a t) : Z = Z' := by
  obtain ⟨R,X,hr,rfl⟩ := h
  exact ContinuousLinearMap.ext fun p => (hr.initial_terminal h' ha ha' le_rfl heq p).symm

/-- Two consecutive intervals give the full terminal operator. Either
interval is allowed to have length zero. -/
theorem IsPivotActionTerminal.compose {hT : 0 ≤ T} {hs : 0 ≤ s} {hD : 0 ≤ D}
    {L : B[T]} {L₁ : B[s]} {L₂ : B[D]} {Z Z₁ Z₂ : H →L[ℝ] H}
    {a a₁ a₂ : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionTerminal hT S L Z) (h₁ : IsPivotActionTerminal hs S L₁ Z₁)
    (h₂ : IsPivotActionTerminal hD S L₂ Z₂) (ha : RepresentsPivotAction L a)
    (ha₁ : RepresentsPivotAction L₁ a₁) (ha₂ : RepresentsPivotAction L₂ a₂)
    (he : s+D = T) (he₁ : ∀ᵐ t ∂τ[s], a₁ t = a t) (he₂ : ∀ᵐ t ∂τ[D], a₂ t = a (s+t)) :
    Z₂.comp Z₁ = Z := by
  obtain ⟨R,X,hr,rfl⟩ := h
  refine ContinuousLinearMap.ext fun p => ?_
  have hi := hr.initial_terminal h₁ ha ha₁ ((le_add_of_nonneg_right hD).trans_eq he) he₁ p
  have hf := hr.restart_terminal h₂ ha ha₂ hs he.le he₂ p
  exact (congrArg Z₂ hi).trans (hf.trans (congrArg (R p) (Subtype.ext he)))

theorem IsPivotActionTerminal.zero {hT : 0 ≤ T} {L : B[T]} {Z : H →L[ℝ] H}
    (h : IsPivotActionTerminal hT S L Z) (he : T = 0) : Z = ContinuousLinearMap.id ℝ H := by
  obtain ⟨R,X,hr,rfl⟩ := h
  exact ContinuousLinearMap.ext fun p =>
    (congrArg (R p) (show (⟨T,hT,le_rfl⟩ : Icc (0 : ℝ) T) = ⟨0,le_rfl,hT⟩ from
      Subtype.ext he)).trans (hr.1 p)

end DufetelleMath.Analysis
