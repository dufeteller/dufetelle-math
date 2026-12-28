/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticPivotAction

/-! Terminal evaluation of the analytic solution with prescribed initial trace. -/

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

variable [CompleteSpace V] [CompleteSpace H] [SeparableSpace V]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The terminal operator is the evaluation of a continuous trace
paired with the unique weak solution for every initial datum. -/
def IsPivotActionTerminal (hT : 0 ≤ T) (S : V →L[ℝ] H) (L : B) (Z : H →L[ℝ] H) : Prop :=
  ∃ (R : H →L[ℝ] P) (X : H →L[ℝ] U), IsPivotActionPropagation hT S L R X ∧
    Z = (ContinuousMap.evalCLM ℝ ⟨T,right_mem_Icc.mpr hT⟩).comp R

omit [NormedSpace ℝ D] in
private theorem eventually_invertible_at {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {L : D → E →L[ℝ] W} {d : D} (h : ContinuousAt L d) (hi : (L d).IsInvertible) :
    ∀ᶠ z in 𝓝 d, (L z).IsInvertible :=
  h (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)

/-- Analytic dependence of the interval terminal operator. Only the
reference action requires an energy estimate. -/
theorem exists_analytic_pivotActionTerminal (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (hS : Function.Injective S) (hd : DenseRange S)
    (L : D → B) {d : D} (ha : AnalyticAt ℝ L d)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k) (h : IsPivotActionGarding S (L d) κ k) :
    ∃ Z : D → H →L[ℝ] H, AnalyticAt ℝ Z d ∧
      ∀ᶠ p in 𝓝 d, IsPivotActionTerminal hT S (L p) (Z p) := by
  let _ : CompleteSpace G[S] := completeSpace_zeroTraceTimeGraph (hilbertPivotMass S) 0
  let ev : P →L[ℝ] H := ContinuousMap.evalCLM ℝ ⟨T,right_mem_Icc.mpr hT⟩
  have hi := isInvertible_pivotActionEvolution hT S hS (L d) hκ hk h
  have hc : ContinuousAt (fun p => pivotActionEvolution S (L p)) d :=
    (continuous_pivotActionEvolution S).continuousAt.comp ha.continuousAt
  have he := eventually_invertible_at hc hi
  have hx := exists_analytic_pivotActionPropagation hT S hS hd
  refine hx.elim fun R hr => hr.elim fun X hu => ⟨fun p => ev.comp (R (L p)),?_,?_⟩
  · have ht : AnalyticAt ℝ (fun p => R (L p)) d := (hu (L d) hi).2.1.comp ha
    have hv : AnalyticAt ℝ (fun _ : D => ev) d := analyticAt_const
    exact analyticAt_clm_comp hv ht
  · exact he.mono fun p hp => ⟨R (L p),X (L p),(hu (L p) hp).1,rfl⟩

end DufetelleMath.Analysis
