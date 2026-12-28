/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionPropagation
import Foundations.Analysis.AffineTimeGraphPivotBudget

/-! The affine graph of an arbitrary spatial action, for data in the energy space. -/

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

theorem IsPivotActionSolution.affine {S : V →L[ℝ] H} {L : B} {v : V} {u : U}
    (hu : IsPivotActionSolution S L (S v) u) :
    ∃ g : G[S], g.val.1 = u - Lp.const 2 τ v ∧ g.val.2 = -(L u) := by
  let J := hilbertPivotMass S
  let M := J.compLpL 2 τ
  have hc : M (Lp.const 2 τ v) = Lp.const 2 τ (initialPivotDual S (S v)) := by
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL (Lp.const 2 τ v),Lp.coeFn_const 2 τ v,
      Lp.coeFn_const 2 τ (initialPivotDual S (S v))] with s h h₁ h₂
    change M (Lp.const 2 τ v) s = _ at h
    rw [h,h₁,h₂]
    rfl
  have hm : M (u - Lp.const 2 τ v) - timePrimitiveLp 0 (-(L u)) = 0 := by
    rw [map_sub M,hc]
    exact sub_eq_zero.mpr hu
  exact ⟨⟨(u - Lp.const 2 τ v,-(L u)),hm⟩,rfl,rfl⟩

variable [CompleteSpace V] [CompleteSpace H]

/-- The affine state, its dual derivative and the observed continuous
path all correspond to the same graph element. -/
theorem IsPivotActionPropagation.affine {hT : 0 ≤ T} {S : V →L[ℝ] H}
    {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h : IsPivotActionPropagation hT S L R X) (v : V) :
    ∃ g : G[S], R (S v) = affineZeroTracePivot hT S v g ∧
      (∀ᵐ s ∂τ, X (S v) s = v + g.val.1 s) ∧ g.val.2 = -(L (X (S v))) := by
  let p := S v
  let c : P := ContinuousMap.const _ p
  let u := X p
  have hu : IsPivotActionSolution S L (S v) u := (h.2.2 p _).mpr rfl
  refine hu.affine.elim fun g hg => ?_
  have heq : ∀ᵐ s ∂τ, u s = v + g.val.1 s := by
    rw [hg.1]
    filter_upwards [Lp.coeFn_sub u (Lp.const 2 τ v),Lp.coeFn_const 2 τ v] with s hs hc
    rw [hs,Pi.sub_apply,hc,Function.const_apply,add_sub_cancel]
  refine ⟨g,?_,heq,hg.2⟩
  have hsub : (R p-c,g.val.1) ∈ timeContinuousImageGraph hT S := by
    have hm := (mem_timeContinuousImageGraph_iff hT S (R p) u).mp (h.2.1 p)
    refine (mem_timeContinuousImageGraph_iff hT S _ _).mpr ?_
    refine (hm.and heq).mono fun s hs => ?_
    change R p (clampTimeInterval hT s) - S v = S (g.val.1 s)
    exact sub_eq_iff_eq_add'.mpr (hs.1.trans ((congrArg S hs.2).trans (map_add S _ _)))
  have hzero : (R p-c) ⟨0,le_rfl,hT⟩ = 0 := sub_eq_zero.mpr (h.1 p)
  have ht := zeroTracePivotTrace_spec hT S g
  have he := continuousPivotTrace_unique hT S g.val.1 (R p-c) _ hzero ht.1 hsub ht.2.1
  exact sub_eq_iff_eq_add'.mp he

end DufetelleMath.Analysis
