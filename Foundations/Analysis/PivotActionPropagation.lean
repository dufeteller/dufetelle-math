/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionSolution

/-! Bounded propagation of arbitrary pivot data by a zero-trace correction. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)
local notation "G[" S "]" => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)

/-- The trace and state maps specify the same weak solution with the
given initial pivot value. Uniqueness is part of the characterization. -/
def IsPivotActionPropagation (hT : 0 ≤ T) (S : V →L[ℝ] H) (L : B)
    (R : H →L[ℝ] P) (X : H →L[ℝ] U) : Prop :=
  (∀ p, R p ⟨0,le_rfl,hT⟩ = p) ∧
  (∀ p, (R p,X p) ∈ timeContinuousImageGraph hT S) ∧
  ∀ p u, IsPivotActionSolution S L p u ↔ u = X p

/-- Correction map from initial data to the zero-trace graph. -/
noncomputable def pivotActionCorrection (S : V →L[ℝ] H) (L₀ : B)
    (X : H →L[ℝ] U) (L : B) : H →L[ℝ] G[S] :=
  (pivotActionEvolution S L).inverse.comp ((L-L₀).comp X)

/-- Retrieve the corrected state from its graph coordinate. -/
noncomputable def pivotActionState (S : V →L[ℝ] H) (L₀ : B)
    (X : H →L[ℝ] U) (L : B) : H →L[ℝ] U :=
  let Q := (ContinuousLinearMap.fst ℝ U F).comp
    (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0).subtypeL
  X - Q.comp (pivotActionCorrection S L₀ X L)

variable [CompleteSpace V] [CompleteSpace H]

/-- Retrieve the continuous trace from the same correction. -/
noncomputable def pivotActionTrace (hT : 0 ≤ T) (S : V →L[ℝ] H) (L₀ : B)
    (R : H →L[ℝ] P) (X : H →L[ℝ] U) (L : B) : H →L[ℝ] P :=
  R - (zeroTracePivotTrace hT S).comp (pivotActionCorrection S L₀ X L)

omit [CompleteSpace V] [CompleteSpace H] in
theorem IsPivotActionPropagation.state_iff {hT : 0 ≤ T} {S : V →L[ℝ] H}
    {L₀ : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h₀ : IsPivotActionPropagation hT S L₀ R X) (L : B)
    (hi : (pivotActionEvolution S L).IsInvertible) :
    ∀ p u, IsPivotActionSolution S L p u ↔ u = pivotActionState S L₀ X L p := by
  intro p u
  let g := pivotActionCorrection S L₀ X L p
  have he : pivotActionEvolution S L g = (L-L₀) (X p) :=
    hi.self_apply_inverse ((L-L₀) (X p))
  have hx : IsPivotActionSolution S L p (X p - g.val.1) :=
    ((h₀.2.2 p (X p)).mpr rfl).correct L g he
  change IsPivotActionSolution S L p u ↔ u = X p - g.val.1
  exact ⟨fun hu => hu.unique hx hi.bijective.1,fun hu => hu.symm ▸ hx⟩

theorem IsPivotActionPropagation.correct {hT : 0 ≤ T} {S : V →L[ℝ] H}
    {L₀ : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h₀ : IsPivotActionPropagation hT S L₀ R X) (L : B)
    (hi : (pivotActionEvolution S L).IsInvertible) :
    IsPivotActionPropagation hT S L (pivotActionTrace hT S L₀ R X L) (pivotActionState S L₀ X L) := by
  let g := pivotActionCorrection S L₀ X L
  let tr := zeroTracePivotTrace hT S
  refine ⟨?_,?_,h₀.state_iff L hi⟩
  · intro p
    change R p ⟨0,le_rfl,hT⟩ - tr (g p) ⟨0,le_rfl,hT⟩ = p
    rw [h₀.1 p,(zeroTracePivotTrace_spec hT S (g p)).1,sub_zero]
  · intro p
    let K : Submodule ℝ (P × U) := timeContinuousImageGraph hT S
    have h₁ : (R p, X p) ∈ K := h₀.2.1 p
    have h₂ : (tr (g p), (g p).val.1) ∈ K := (zeroTracePivotTrace_spec hT S (g p)).2.1
    have hh : (R p,X p) - (tr (g p),(g p).val.1) ∈ K := K.sub_mem h₁ h₂
    exact hh

end DufetelleMath.Analysis
