/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotFormFlow
import Foundations.Analysis.TimeContinuousImageGraphUniqueness

/-! Identify an orbit from its dual primitive, state and initial trace. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : V →L[ℝ] H)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T)
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "Y" => (V →L[ℝ] ℝ)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] (Lp Y 2 τ : Type _))
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0:ℝ) T

/-- A whole-line representative with the right dual primitive gives the
same Bochner solution as the terminal family on the restricted interval. -/
theorem RepresentsPivotAction.solution_of_primitive {L : B}
    (hL : RepresentsPivotAction L a) (v : V) (u : U) (w : ℝ → Y)
    (hw : ∀ᵐ t ∂τ, J (u t-v) = ∫ s in 0..t, w s)
    (he : ∀ᵐ t ∂τ, ∀ z : V, w t z + a t (u t) z = 0) :
    IsPivotActionSolution S L (S v) u := by
  let c := initialPivotDual S (S v)
  have heq : -(L u) =ᵐ[τ] w := by
    filter_upwards [Lp.coeFn_neg (L u),hL u,he] with t hn hl ht
    rw [hn,Pi.neg_apply,hl]
    exact ContinuousLinearMap.ext fun z => (eq_neg_of_add_eq_zero_left (ht z)).symm
  apply Lp.ext
  filter_upwards [(J).coeFn_compLpL u,Lp.coeFn_const 2 τ c,
    Lp.coeFn_sub ((J).compLpL 2 τ u) (Lp.const 2 τ c),
    timePrimitiveLp_coe 0 (-(L u)),hw,ae_restrict_mem measurableSet_Ioc]
    with t hm hc hs ht hh hi
  change t ∈ Ioc 0 T at hi
  have sub : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right hi.2
  have eq := ae_mono (Measure.restrict_mono sub (le_refl (volume : Measure ℝ))) heq
  rw [hs,Pi.sub_apply,hm,hc,ht,intervalIntegral.integral_of_le hi.1.le,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub,integral_congr_ae eq]
  rw [map_sub] at hh
  rw [intervalIntegral.integral_of_le hi.1.le] at hh
  exact hh

private theorem pivotFormFlow_at_zero {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S a F)
    (ht : 0 ≤ T) : ∃ L : B, RepresentsPivotAction L a ∧ IsPivotActionTerminal ht S L (F 0 T) := by
  let step (D : ℝ) : Prop := ∃ (hd : 0 ≤ D)
    (L : (Lp V 2 (volume.restrict (Ioc 0 D)) : Type _) →L[ℝ]
      (Lp Y 2 (volume.restrict (Ioc 0 D)) : Type _)),
      RepresentsPivotAction L (fun l => a (0+l)) ∧ IsPivotActionTerminal hd S L (F 0 T)
  have he : step T := (congrArg step (sub_zero T)).mp (h 0 T ht)
  obtain ⟨_,L,ha,hZ⟩ := he
  refine ⟨L,?_,hZ⟩
  exact (congrArg (RepresentsPivotAction L)
    (show (fun l : ℝ => a (0+l)) = a by funext l; rw [zero_add])).mp ha

/-- Identify a continuous solution with the evolution from time zero.
The initial value is retained even on a degenerate time interval. -/
theorem IsPivotFormFlow.from_zero {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S a F)
    (v : V) (u : U) (w : ℝ → Y) (tr : C(Θ,H))
    (hw : ∀ᵐ t ∂τ, J (u t-v) = ∫ s in 0..t, w s)
    (he : ∀ᵐ t ∂τ, ∀ z : V, w t z + a t (u t) z = 0)
    (ht : ∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t))
    (hi : tr ⟨0,le_rfl,hT⟩ = S v) (t : Θ) : F 0 t (S v) = tr t := by
  obtain ⟨L,hL,R,X,hR,_⟩ := pivotFormFlow_at_zero S a h hT
  have hu := RepresentsPivotAction.solution_of_primitive S a hL v u w hw he
  have hx := (hR.2.2 _ _).mp hu
  have ht' := (mem_timeContinuousImageGraph_iff hT S tr u).mpr ht
  have eq := timeContinuousImageGraph_eq_of_energy_initial hT S
    ⟨(tr,u),ht'⟩ ⟨(R (S v),X (S v)),hR.2.1 _⟩ hx (hi.trans (hR.1 _).symm)
  have er : tr = R (S v) := congrArg (fun y => y.val.1) eq
  obtain ⟨_,hl',hZ⟩ := pivotFormFlow_at_zero S a h t.2.1
  rw [er]
  exact hR.initial_terminal hZ hL hl' t.2.2 (ae_of_all _ fun _ => rfl) _

end DufetelleMath.Analysis
