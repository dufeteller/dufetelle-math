/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionAffine
import Foundations.Analysis.WholeVolumeAffineTimeGraph

/-! Weak time equations for an operator specified by its action on each path. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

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

/-- A family of spatial forms represents the action if it acts
pointwise in time on each energy state. -/
def RepresentsPivotAction (L : B) (a : ℝ → V →L[ℝ] Y) : Prop :=
  ∀ u : U, ∀ᵐ t ∂τ, L u t = a t (u t)

theorem RepresentsPivotAction.garding {L : B} {a : ℝ → V →L[ℝ] Y}
    (h : RepresentsPivotAction L a) (S : V →L[ℝ] H) {κ k : ℝ}
    (hG : ∀ᵐ t ∂τ, ∀ v, κ * ‖v‖^2 ≤ a t v v + k/2 * ‖S v‖^2) :
    IsPivotActionGarding S L κ k := by
  intro u
  filter_upwards [h u,hG] with t he ht
  rw [he]
  exact ht _

variable [CompleteSpace V] [CompleteSpace H]

/-- The trace has a representative solving the spatial weak equation
against every test at almost every date. -/
theorem IsPivotActionPropagation.equation {hT : 0 ≤ T} {S : V →L[ℝ] H}
    {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U} {a : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionPropagation hT S L R X) (ha : RepresentsPivotAction L a) (v : V) :
    ∃ (u : Lp V 2 (volume : Measure ℝ)) (w : ℝ → Y),
      MemLp w 2 volume ∧ StronglyMeasurable w ∧
      (∀ᵐ t ∂τ, hilbertPivotMass S (u t-v) = ∫ s in 0..t, w s) ∧
      (∀ᵐ t ∂τ, R (S v) (clampTimeInterval hT t) = S (u t)) ∧
      (∀ᵐ t ∂τ, ∀ z, w t z + a t (u t) z = 0) := by
  refine (h.affine v).elim fun g hg => ?_
  have hh := exists_wholeVolume_affineTimeGraph_representatives hT S v g
  refine hh.elim fun u hu => hu.elim fun w hw => ?_
  refine ⟨u,w,hw.1,hw.2.1,hw.2.2.1,?_,?_⟩
  · rw [hg.1]
    exact hw.2.2.2.1
  · let x := X (S v)
    have hx : ∀ᵐ t ∂τ, u t = x t :=
      (hw.2.2.2.2.1.and hg.2.1).mono fun _ ht => ht.1.trans ht.2.symm
    have hd : w =ᵐ[τ] ⇑(-(L x)) := hg.2.2 ▸ hw.2.2.2.2.2
    filter_upwards [hd,hx,ha x,Lp.coeFn_neg (L x)] with t ht hu' ha' hn z
    rw [ht,hn,Pi.neg_apply,ha',hu']
    exact neg_add_cancel _

end DufetelleMath.Analysis
