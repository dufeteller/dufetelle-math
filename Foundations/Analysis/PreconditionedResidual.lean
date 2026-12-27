/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Convex

/-! Local existence and residual bounds for a preconditioned equation. -/

open Metric Set
open scoped NNReal

namespace DufetelleMath.Analysis

private theorem preconditioned_lipschitzOnWith
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (G' : E → E →L[ℝ] F) (L : F ≃L[ℝ] E)
    (x₀ : E) {r : ℝ} {q : ℝ≥0}
    (hD : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt G (G' x) (closedBall x₀ r) x)
    (hsmall : ∀ x ∈ closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp (G' x)‖ ≤ q) :
    LipschitzOnWith q (fun x => x - L (G x)) (closedBall x₀ r) := by
  let s := closedBall x₀ r
  let N (x : E) := x - L (G x)
  let N' (x : E) := ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp (G' x)
  have different (x : E) (hx : x ∈ s) : HasFDerivWithinAt N (N' x) s x :=
    (hasFDerivWithinAt_id x s).sub ((L.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x (hD x hx)))
  exact (convex_closedBall x₀ r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le different
    (fun x hx => hsmall x hx)

private theorem exists_unique_zero_of_lipschitz_preconditioned_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (L : F ≃L[ℝ] E) (x₀ : E) {r : ℝ} (hr : 0 ≤ r)
    {q : ℝ≥0} (hq : q < 1)
    (lipschitz : LipschitzOnWith q (fun x => x - L (G x)) (closedBall x₀ r))
    (hself : MapsTo (fun x => x - L (G x)) (closedBall x₀ r) (closedBall x₀ r)) :
    ∃ x ∈ closedBall x₀ r, G x = 0 ∧
      (∀ y ∈ closedBall x₀ r, G y = 0 → y = x) ∧
      ∀ y ∈ closedBall x₀ r, ‖y - x‖ ≤ ‖L (G y)‖ / (1 - (q : ℝ)) := by
  let s := closedBall x₀ r
  let N (x : E) := x - L (G x)
  have hx₀ : x₀ ∈ s := mem_closedBall_self hr
  have residual (x : E) : dist x (N x) = ‖L (G x)‖ := by
    rw [dist_eq_norm]
    have eq : x - N x = L (G x) := by dsimp only [N]; abel
    rw [eq]
  let _ : CompleteSpace s := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
  let Nₛ : s → s := hself.restrict N s s
  have contract : ContractingWith q Nₛ := ⟨hq, fun x y => lipschitz x.prop y.prop⟩
  let root : s := ContractingWith.fixedPoint Nₛ contract
  have hroot : Function.IsFixedPt Nₛ root := contract.fixedPoint_isFixedPt
  have hEq : N root.val = root.val := congrArg Subtype.val hroot.eq
  have hzero : G root.val = 0 := by
    apply L.injective
    rw [map_zero]
    exact sub_eq_self.mp hEq
  refine ⟨root.val, root.prop, hzero, ?_, ?_⟩
  · intro y hy hyzero
    let Y : s := ⟨y, hy⟩
    have hf : Function.IsFixedPt Nₛ Y := by
      apply Subtype.ext
      change y - L (G y) = y
      simp [hyzero]
    exact congrArg Subtype.val (contract.fixedPoint_unique hf)
  · intro y hy
    let Y : s := ⟨y, hy⟩
    have h := contract.dist_fixedPoint_le Y
    change dist y root.val ≤ dist y (N y) / (1 - (q : ℝ)) at h
    rw [dist_eq_norm y root.val, residual] at h
    exact h

/-- An invariant closed ball and a derivative contraction bound give a unique
zero with an error estimate at every reconstructed point in the ball. -/
theorem exists_unique_zero_of_preconditioned_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (G' : E → E →L[ℝ] F) (L : F ≃L[ℝ] E)
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {q : ℝ≥0} (hq : q < 1)
    (hD : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt G (G' x) (closedBall x₀ r) x)
    (hsmall : ∀ x ∈ closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp (G' x)‖ ≤ q)
    (hself : MapsTo (fun x => x - L (G x)) (closedBall x₀ r) (closedBall x₀ r)) :
    ∃ x ∈ closedBall x₀ r, G x = 0 ∧
      (∀ y ∈ closedBall x₀ r, G y = 0 → y = x) ∧
      ∀ y ∈ closedBall x₀ r, ‖y - x‖ ≤ ‖L (G y)‖ / (1 - (q : ℝ)) := by
  exact exists_unique_zero_of_lipschitz_preconditioned_ball G L x₀ hr hq
    (preconditioned_lipschitzOnWith G G' L x₀ hD hsmall) hself

/-- A derivative bound and a residual at the center give a unique zero of
the equation in the closed ball. Every point in the ball has its distance
to this zero bounded by its preconditioned residual divided by `1 - q`. -/
theorem exists_zero_of_preconditioned_residual
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (G' : E → E →L[ℝ] F) (L : F ≃L[ℝ] E)
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {q : ℝ≥0} (hq : q < 1)
    (hD : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt G (G' x) (closedBall x₀ r) x)
    (hsmall : ∀ x ∈ closedBall x₀ r, ‖ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp (G' x)‖ ≤ q)
    (hres : ‖L (G x₀)‖ ≤ (1 - (q : ℝ)) * r) :
    ∃ x ∈ closedBall x₀ r, G x = 0 ∧
      ∀ y ∈ closedBall x₀ r, ‖y - x‖ ≤ ‖L (G y)‖ / (1 - (q : ℝ)) := by
  let s := closedBall x₀ r
  let N (x : E) := x - L (G x)
  have lipschitz : LipschitzOnWith q N s := preconditioned_lipschitzOnWith G G' L x₀ hD hsmall
  have hx₀ : x₀ ∈ s := mem_closedBall_self hr
  have residual (x : E) : dist x (N x) = ‖L (G x)‖ := by
    rw [dist_eq_norm]
    have eq : x - N x = L (G x) := by dsimp only [N]; abel
    rw [eq]
  have self : MapsTo N s s := by
    intro x hx
    apply mem_closedBall.mpr
    calc
      dist (N x) x₀ ≤ dist (N x) (N x₀) + dist (N x₀) x₀ := dist_triangle ..
      _ ≤ (q : ℝ) * dist x x₀ + ‖L (G x₀)‖ := by
        rw [dist_comm (N x₀), residual]
        exact add_le_add (lipschitz.dist_le_mul x hx x₀ hx₀) le_rfl
      _ ≤ (q : ℝ) * r + (1 - (q : ℝ)) * r :=
        add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) q.coe_nonneg) hres
      _ = r := by ring
  obtain ⟨root, hroot, hzero, _, herror⟩ :=
    exists_unique_zero_of_lipschitz_preconditioned_ball G L x₀ hr hq lipschitz self
  exact ⟨root, hroot, hzero, herror⟩

end DufetelleMath.Analysis
