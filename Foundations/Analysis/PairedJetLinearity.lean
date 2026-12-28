/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ObservedOrbitJetLinearity

/-! Bounded linear reconstruction of states from two jointly separating rows of linear jets. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A linear family of smooth orbits has linear observed derivatives through the
common order of smoothness, even when the generating operator is unbounded. -/
theorem isLinearMap_observed_iteratedDeriv {X G H : Type*}
    [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : ℝ → G →L[ℝ] G) (L : G →L[ℝ] H) (u : X → G) (hu : IsLinearMap ℝ u)
    {n : ℕ} (h : ∀ x, ContDiff ℝ n (fun d => P d (u x))) {k : ℕ} (hk : k ≤ n) :
    IsLinearMap ℝ (fun x => L (iteratedDeriv k (fun d => P d (u x)) 0)) := by
  have smooth (x : X) := (h x).of_le (show (k : ℕ∞ω) ≤ n by exact_mod_cast hk)
  let v (z : G) := L (iteratedDeriv k (fun d => P d z) 0)
  constructor
  · intro x y
    have e : v (u x+u y) = v (u x)+v (u y) := by
      simpa only [one_smul] using
        observed_iteratedDeriv_linearCombination P L (u x) (u y) 1 1 (smooth x) (smooth y)
    exact (congrArg v (hu.map_add x y)).trans e
  · intro r x
    have e : v (r • u x) = r • v (u x) := by
      simpa only [zero_smul,add_zero] using
        observed_iteratedDeriv_linearCombination P L (u x) (u x) r 0 (smooth x) (smooth x)
    exact (congrArg v (hu.map_smul r x)).trans e

/-- Two families of linear coordinates which jointly determine the state lift
pointwise solutions with a common bound to a single continuous linear operator. -/
theorem exists_continuousLinearMap_of_two_observations
    {X Y ι κ : Type*} {U : ι → Type*} {V : κ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [∀ i, AddCommMonoid (U i)] [∀ i, Module ℝ (U i)]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)]
    (p : ∀ i, Y → U i) (q : ∀ j, Y → V j)
    (hp : ∀ i, IsLinearMap ℝ (p i)) (hq : ∀ j, IsLinearMap ℝ (q j))
    (hExt : ∀ y z, (∀ i, p i y = p i z) → (∀ j, q j y = q j z) → y = z)
    (a : ∀ i, X → U i) (b : ∀ j, X → V j)
    (ha : ∀ i, IsLinearMap ℝ (a i)) (hb : ∀ j, IsLinearMap ℝ (b j))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ∃ y, ‖y‖ ≤ K*‖x‖ ∧ (∀ i, p i y = a i x) ∧ (∀ j, q j y = b j x)) :
    ∃ S : X →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ x, (∀ i, p i (S x) = a i x) ∧ (∀ j, q j (S x) = b j x) := by
  choose f hf he using h
  have linear : IsLinearMap ℝ f := by
    constructor
    · intro x y
      apply hExt
      · intro i
        exact ((he _).1 i).trans (((ha i).map_add x y).trans
          (((hp i).map_add (f x) (f y)).trans (congrArg₂ (·+·) ((he x).1 i) ((he y).1 i))).symm)
      · intro j
        exact ((he _).2 j).trans (((hb j).map_add x y).trans
          (((hq j).map_add (f x) (f y)).trans (congrArg₂ (·+·) ((he x).2 j) ((he y).2 j))).symm)
    · intro r x
      apply hExt
      · intro i
        exact ((he _).1 i).trans (((ha i).map_smul r x).trans
          (((hp i).map_smul r (f x)).trans (congrArg (r • ·) ((he x).1 i))).symm)
      · intro j
        exact ((he _).2 j).trans (((hb j).map_smul r x).trans
          (((hq j).map_smul r (f x)).trans (congrArg (r • ·) ((he x).2 j))).symm)
  exact ⟨(linear.mk' f).mkContinuous K hf,(linear.mk' f).mkContinuous_norm_le hK hf,he⟩

end DufetelleMath.Analysis
