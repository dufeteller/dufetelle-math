/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionPropagation
import Foundations.Analysis.PivotActionInverse
import Foundations.Analysis.AffineActionCorrection

/-! Analytic weak propagation for actions on Bochner states. -/

open TopologicalSpace Filter MeasureTheory Set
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

variable [CompleteSpace V] [CompleteSpace H]

private theorem continuous_add_action {E W Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : E →L[ℝ] Z) (Q : E →L[ℝ] W) :
    Continuous (fun L : W →L[ℝ] Z => D + L.comp Q) :=
  continuous_const.add (continuous_id.clm_comp continuous_const)

omit [CompleteSpace V] [CompleteSpace H] in
theorem continuous_pivotActionEvolution (S : V →L[ℝ] H) :
    Continuous (pivotActionEvolution (T := T) S) := by
  let G₀ := zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
  let D := (ContinuousLinearMap.snd ℝ U F).comp G₀.subtypeL
  let Q := (ContinuousLinearMap.fst ℝ U F).comp G₀.subtypeL
  exact continuous_add_action D Q

/-- Both solution operators depend analytically on the space-time
action throughout the open set where the zero-trace problem is invertible. -/
theorem analyticAt_pivotActionPropagation (hT : 0 ≤ T) (S : V →L[ℝ] H) (L₀ : B)
    (R : H →L[ℝ] P) (X : H →L[ℝ] U) {L : B} (hi : (pivotActionEvolution S L).IsInvertible) :
    AnalyticAt ℝ (pivotActionTrace hT S L₀ R X) L ∧ AnalyticAt ℝ (pivotActionState S L₀ X) L := by
  let G₀ := zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
  let _ : CompleteSpace G[S] := completeSpace_zeroTraceTimeGraph (hilbertPivotMass S) 0
  let D := (ContinuousLinearMap.snd ℝ U F).comp G₀.subtypeL
  let Q := (ContinuousLinearMap.fst ℝ U F).comp G₀.subtypeL
  exact ⟨analyticAt_affine_action_correction D Q L₀ X R (zeroTracePivotTrace hT S) (L := L) hi,
    analyticAt_affine_action_correction D Q L₀ X X Q (L := L) hi⟩

variable [SeparableSpace V]

theorem exists_pivotActionReference (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (hS : Function.Injective S) (hd : DenseRange S) :
    ∃ (L₀ : B) (R : H →L[ℝ] P) (X : H →L[ℝ] U), IsPivotActionPropagation hT S L₀ R X := by
  obtain ⟨a,E,hE,ha⟩ := exists_rieszPivotReference hT S hS
  have hG : ∀ᵐ t ∂τ, ∀ u : V, 1*‖u‖^2 ≤ a t u u+0/2*‖S u‖^2 := by
    filter_upwards [ha] with t ht u
    rw [ht,one_mul,zero_div,zero_mul,add_zero]
  have hb := exists_densePivotWeakEvolution hT one_pos (le_refl (0 : ℝ)) S hd a E hE hG
  refine hb.elim fun R h => h.elim fun X hx => ?_
  exact ⟨lpTopOperatorFamily τ 2 a,R,X,hx.2.2.2⟩

/-- One analytic pair of solution operators works on the entire
invertibility set, in particular for every Gårding action. -/
theorem exists_analytic_pivotActionPropagation (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (hS : Function.Injective S) (hd : DenseRange S) :
    ∃ (R : B → H →L[ℝ] P) (X : B → H →L[ℝ] U),
      ∀ L, (pivotActionEvolution S L).IsInvertible →
        IsPivotActionPropagation hT S L (R L) (X L) ∧
        AnalyticAt ℝ R L ∧ AnalyticAt ℝ X L := by
  obtain ⟨L₀,R,X,h⟩ := exists_pivotActionReference hT S hS hd
  exact ⟨pivotActionTrace hT S L₀ R X,pivotActionState S L₀ X,
    fun L hi => ⟨h.correct L hi,analyticAt_pivotActionPropagation hT S L₀ R X hi⟩⟩

end DufetelleMath.Analysis
