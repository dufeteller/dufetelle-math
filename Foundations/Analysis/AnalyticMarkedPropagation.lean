/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analytic linear propagators and their composition at finitely many dates. -/

open Set ContinuousLinearMap
open scoped Ring Topology

namespace DufetelleMath.Analysis

variable {D E F G X Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Composition of two bounded linear maps depending analytically on the same parameter. -/
theorem analyticAt_clm_comp {a : D → F →L[ℝ] G} {b : D → E →L[ℝ] F} {d : D}
    (ha : AnalyticAt ℝ a d) (hb : AnalyticAt ℝ b d) :
    AnalyticAt ℝ (fun d => (a d).comp (b d)) d :=
  ((compL ℝ E F G).analyticAt_bilinear (a d,b d)).comp₂ ha hb

/-- An invertible bounded operator between Banach spaces has an analytic inverse locally. -/
theorem analyticAt_clm_inverse [CompleteSpace X] {L : X →L[ℝ] Y} (hL : L.IsInvertible) :
    AnalyticAt ℝ (ContinuousLinearMap.inverse : (X →L[ℝ] Y) → Y →L[ℝ] X) L := by
  obtain ⟨e, rfl⟩ := hL
  let S : (X →L[ℝ] Y) →L[ℝ] X →L[ℝ] X := compL ℝ X Y X e.symm
  let R : (X →L[ℝ] X) →L[ℝ] Y →L[ℝ] X := (compL ℝ Y X X).flip e.symm
  have hS : S (e : X →L[ℝ] Y) = (1 : X →L[ℝ] X) := by ext x; simp [S,one_def]
  have hI : AnalyticAt ℝ (Ring.inverse : (X →L[ℝ] X) → X →L[ℝ] X)
      (S (e : X →L[ℝ] Y)) := by
    rw [hS]
    exact analyticAt_inverse (1 : (X →L[ℝ] X)ˣ)
  exact ((R.analyticAt _).comp (hI.comp (S.analyticAt _))).congr
    (Filter.Eventually.of_forall fun f => (inverse_eq_ringInverse e f).symm)

/-- For an initial-trace lift, solve the homogeneous linear equation by adding
an invertible zero-trace correction and then taking the terminal trace. -/
noncomputable def linearTracePropagator
    (trace : F →L[ℝ] E) (lift : E →L[ℝ] F) (zeroTrace : X →L[ℝ] F) (L : F →L[ℝ] Y) :
    E →L[ℝ] E := trace.comp (lift - zeroTrace.comp ((L.comp zeroTrace).inverse.comp (L.comp lift)))

/-- The trace propagator is analytic in the operator on a neighborhood of an
invertible zero-trace problem. -/
theorem analyticAt_linearTracePropagator [CompleteSpace X]
    (trace : F →L[ℝ] E) (lift : E →L[ℝ] F) (zeroTrace : X →L[ℝ] F)
    {L : D → F →L[ℝ] Y} {d : D} (hL : AnalyticAt ℝ L d) (hInv : ((L d).comp zeroTrace).IsInvertible) :
    AnalyticAt ℝ (fun d => linearTracePropagator trace lift zeroTrace (L d)) d := by
  have hZ : AnalyticAt ℝ (fun _ : D => zeroTrace) d := analyticAt_const
  have hLift : AnalyticAt ℝ (fun _ : D => lift) d := analyticAt_const
  have hTrace : AnalyticAt ℝ (fun _ : D => trace) d := analyticAt_const
  have hA := analyticAt_clm_comp hL hZ
  have hB := analyticAt_clm_comp hL hLift
  have hC : AnalyticAt ℝ (fun x => ((L x).comp zeroTrace).inverse) d :=
    AnalyticAt.comp (f := fun x : D => (L x).comp zeroTrace) (analyticAt_clm_inverse hInv) hA
  have hS := analyticAt_clm_comp hZ (analyticAt_clm_comp hC hB)
  exact analyticAt_clm_comp hTrace (hLift.sub hS)

/-- For an invertible zero-trace problem, the corrected lift satisfies the
homogeneous equation and retains the given initial trace. -/
theorem linearTracePropagator_corrected_lift
    (initial : F →L[ℝ] E) (lift : E →L[ℝ] F) (zeroTrace : X →L[ℝ] F) (L : F →L[ℝ] Y)
    (hLift : ∀ x, initial (lift x) = x) (hZero : ∀ x, initial (zeroTrace x) = 0)
    (hInv : (L.comp zeroTrace).IsInvertible) (x : E) :
    let u := lift x - zeroTrace ((L.comp zeroTrace).inverse (L (lift x)))
    initial u = x ∧ L u = 0 := by
  dsimp only
  rw [map_sub, hLift, hZero, sub_zero, map_sub]
  change x = x ∧ L (lift x) - (L.comp zeroTrace) ((L.comp zeroTrace).inverse (L (lift x))) = 0
  rw [hInv.self_apply_inverse, sub_self]
  exact ⟨rfl,rfl⟩

/-- Apply the interval propagator and marking operator at each date, in chronological order. -/
noncomputable def markedLinearPropagation
    (steps : List ((D → E →L[ℝ] E) × (E →L[ℝ] E))) (d : D) (state : E) : E :=
  steps.foldl (fun x step => step.2 (step.1 d x)) state

/-- Analytic interval propagations and fixed marks give an analytic terminal
functional of the resulting marked density. -/
theorem analyticOnNhd_markedLinearPropagation
    (steps : List ((D → E →L[ℝ] E) × (E →L[ℝ] E))) (S : Set D)
    (h : ∀ step ∈ steps, AnalyticOnNhd ℝ step.1 S)
    {state : D → E} (hs : AnalyticOnNhd ℝ state S) (payoff : E →L[ℝ] ℝ) :
    AnalyticOnNhd ℝ (fun d => payoff (markedLinearPropagation steps d (state d))) S := by
  induction steps generalizing state with
  | nil => exact payoff.comp_analyticOnNhd hs
  | cons step steps ih =>
    have hp : AnalyticOnNhd ℝ (fun d => step.2 (step.1 d (state d))) S := by
      intro d hd
      exact (step.2.analyticAt _).comp (((ContinuousLinearMap.apply ℝ E).analyticAt_bilinear (state d, step.1 d)).comp₂
        (hs d hd) (h step (List.mem_cons_self ..) d hd))
    exact ih (fun step hm => h step (List.mem_cons_of_mem _ hm)) hp

/-- At a fixed market, the norm of a marked propagation is controlled
by the product of the norm bounds of all interval propagators and
marking operators. -/
theorem norm_markedLinearPropagation_le
    {D E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (steps : List ((D → E →L[ℝ] E) × (E →L[ℝ] E))) (d : D) (x : E) :
    ‖markedLinearPropagation steps d x‖ ≤
      (steps.map (fun i => ‖i.2‖ * ‖i.1 d‖)).prod*‖x‖ := by
  induction steps generalizing x with
  | nil => simp [markedLinearPropagation]
  | cons y ys ih =>
    have h := ih (y.2 (y.1 d x))
    have hNorm : ‖y.2 (y.1 d x)‖ ≤ ‖y.2‖*‖y.1 d‖*‖x‖ :=
      ((y.2).le_opNorm _).trans <| by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((y.1 d).le_opNorm _) (norm_nonneg _)
    have hProd : 0 ≤ (ys.map (fun i => ‖i.2‖*‖i.1 d‖)).prod :=
      List.prod_nonneg fun i hi => by
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
        positivity
    simpa only [markedLinearPropagation,List.foldl_cons,List.map_cons,List.prod_cons] using
      (h.trans (mul_le_mul_of_nonneg_left hNorm hProd)).trans_eq (by ring)

end DufetelleMath.Analysis
