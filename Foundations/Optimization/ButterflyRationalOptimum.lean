/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalPolyhedronDual
import Foundations.Optimization.RationalPolyhedronOptimum
import Foundations.Optimization.ButterflyExtrema

/-! Existence of an exact rational primal and dual pair for the butterfly resource program. -/

open Set
open scoped BigOperators

namespace DufetelleMath.Optimization.ButterflyBudget

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private def inequalityMatrix (A : I → J → ℚ) : J ⊕ I → J → ℚ
  | .inl k, j => if k = j then -1 else 0
  | .inr i, j => A i j

private def inequalityBound (capacity : I → ℚ) : J ⊕ I → ℚ :=
  Sum.elim (fun _ => 0) capacity

omit [Fintype I] in
private theorem inequalityRegion (A : I → J → ℚ) (capacity : I → ℚ) :
    rationalPolyhedron (inequalityMatrix A) (inequalityBound capacity) =
      region (fun i j => (A i j : ℝ)) (fun i => (capacity i : ℝ)) := by
  ext x
  have he (j : J) : (∑ k, (inequalityMatrix A (.inl j) k : ℝ) * x k) = -x j := by
    rw [Finset.sum_eq_single j]
    · simp [inequalityMatrix]
    · intro k _ hkj
      simp [inequalityMatrix, Ne.symm hkj]
    · simp
  constructor
  · intro hx
    refine ⟨fun j => ?_, fun i => hx (.inr i)⟩
    have hj := hx (.inl j)
    change (∑ k, (inequalityMatrix A (.inl j) k : ℝ) * x k) ≤ ((0 : ℚ) : ℝ) at hj
    rw [he, Rat.cast_zero, neg_nonpos] at hj
    exact hj
  · intro hx
    rintro (j | i)
    · change (∑ k, (inequalityMatrix A (.inl j) k : ℝ) * x k) ≤ ((0 : ℚ) : ℝ)
      rw [he, Rat.cast_zero, neg_nonpos]
      exact hx.1 j
    · exact hx.2 i

/-- Rational butterfly capacities admit a matching rational primal and dual certificate. -/
theorem exists_verified_optimum (A : I → J → ℚ) (capacity : I → ℚ) (reward : J → ℚ)
    (hcolumns : ∀ j, (∑ i, A i j) = 1) (hc : ∀ i, 0 ≤ capacity i) :
    ∃ x : J → ℚ, ∃ y : I → ℚ, verifyOptimum A capacity reward x y = true := by
  classical
  let R := inequalityMatrix A
  let b : J ⊕ I → ℚ := inequalityBound capacity
  let Ar : I → J → ℝ := fun i j => A i j
  let qr : I → ℝ := fun i => capacity i
  let cr : J → ℝ := fun j => reward j
  have hregion : rationalPolyhedron R b = region Ar qr := inequalityRegion A capacity
  have hcol j : ∑ i, Ar i j = (1 : ℝ) := by
    change (∑ i, (A i j : ℝ)) = 1
    exact_mod_cast hcolumns j
  have hcapR i : 0 ≤ qr i := Rat.cast_nonneg.mpr (hc i)
  have hcpt : IsCompact (rationalPolyhedron R b) := by
    rw [hregion]
    exact isCompact_region Ar qr hcol
  have hne : (rationalPolyhedron R b).Nonempty := by
    rw [hregion]
    exact region_nonempty Ar qr hcapR
  obtain ⟨x, hx, hxmax⟩ := exists_rat_isMaxOn_rationalPolyhedron R b cr hcpt hne
  obtain ⟨w, hw, hcomp, hcost⟩ := exists_rational_active_dual R b reward hx hxmax
  let active (i : J ⊕ I) := (∑ j, (R i j : ℝ) * (x j : ℝ)) = (b i : ℝ)
  let _ : Fintype {i // active i} := Fintype.ofFinite {i // active i}
  let μ : J ⊕ I → ℚ := fun i => if hi : active i then w ⟨i, hi⟩ else 0
  let y (i : I) := μ (.inr i)
  have hn (i : J ⊕ I) : 0 ≤ μ i := by
    by_cases h : active i
    · simpa [μ, h] using hw ⟨i, h⟩
    · simp [μ, h]
  have hsum (f : J ⊕ I → ℚ) :
      ∑ i, μ i * f i = ∑ i : {i // active i}, w i * f i.1 := by
    symm
    calc
      _ = ∑ i ∈ Finset.univ.filter active, μ i * f i := by
        apply Finset.sum_bij (fun i _ => i.1)
        · intro i _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
        · intro i _ j _ hh
          exact Subtype.ext hh
        · intro i hi
          exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro i _
          simp [μ, i.property]
      _ = ∑ i, μ i * f i := Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        have hni : ¬active i := by simpa using hi
        simp [μ, hni]
  have hycost : ∑ i, y i * capacity i = dot reward x := by
    have h := hcost
    change ((∑ i : {i // active i}, w i * b i.1 : ℚ) : ℝ) =
      dot (fun j => (reward j : ℝ)) (fun j => (x j : ℝ)) at h
    rw [← hsum b, Fintype.sum_sum_type] at h
    simp only [b, inequalityBound, Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    unfold dot at h ⊢
    change ((∑ i, y i * capacity i : ℚ) : ℝ) =
      ∑ j, (reward j : ℝ) * (x j : ℝ) at h
    exact_mod_cast h
  have hdual (j : J) : reward j ≤ transposeMultiply A y j := by
    have hh := hcomp j
    change (∑ i : {i // active i}, w i * R i.1 j) = reward j at hh
    rw [← hsum (fun i => R i j), Fintype.sum_sum_type] at hh
    have hzero : (∑ i : J, μ (.inl i) * R (.inl i) j) = -μ (.inl j) := by
      rw [Finset.sum_eq_single j]
      · simp [R, inequalityMatrix]
      · intro k _ hk
        simp [R, inequalityMatrix, hk]
      · simp
    rw [hzero] at hh
    calc
      reward j ≤ ∑ i : I, μ (.inr i) * R (.inr i) j := by
        linarith [hn (.inl j)]
      _ = transposeMultiply A y j := by simp [R, inequalityMatrix, y, transposeMultiply, mul_comm]
  have hxR : (fun j => (x j : ℝ)) ∈ region Ar qr := hregion ▸ hx
  have hnon (j : J) : 0 ≤ x j := Rat.cast_nonneg.mp (hxR.1 j)
  have hrow (i : I) : multiply A x i ≤ capacity i := by
    have hh := hxR.2 i
    change (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (capacity i : ℝ) at hh
    unfold multiply dot
    exact_mod_cast hh
  have hfeas := (feasible_iff A capacity reward x hcolumns).mpr ⟨hnon, hrow⟩
  refine ⟨x, y, Bool.and_eq_true_iff.mpr ⟨(LinearProblem.verifyFeasible_eq_true _ _).mpr hfeas, ?_⟩⟩
  apply (LinearProblem.verifyUpper_eq_true _ _ _).mpr
  refine ⟨fun i => ?_, le_rfl, fun j => ?_, ?_⟩
  · change (⟨none, some (capacity i)⟩ : Interval ℚ).support (y i) = some (y i * capacity i)
    by_cases h : y i = 0
    · simp [Interval.support, h]
    · have hp : 0 < y i := lt_of_le_of_ne (hn (.inr i)) (fun e => h e.symm)
      simp [Interval.support, h, hp]
  · exact sub_nonpos.mpr (hdual j)
  · change (∑ i, y i * capacity i) + (∑ i, capacity i) * 0 ≤ dot reward x
    simp [hycost]

end DufetelleMath.Optimization.ButterflyBudget
