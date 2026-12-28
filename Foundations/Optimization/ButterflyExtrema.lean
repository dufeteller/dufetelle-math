/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.ButterflyBudget
import Mathlib.Analysis.Convex.Topology

/-! Compactness and transfer of the two extrema of a butterfly resource program. -/

open Set
open scoped BigOperators

namespace DufetelleMath.Optimization.ButterflyBudget

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The nonnegative allocations obeying all vertex capacities. -/
def region (A : I → J → ℝ) (capacity : I → ℝ) : Set (J → ℝ) :=
  {t | (∀ j, 0 ≤ t j) ∧ (∀ i, multiply A t i ≤ capacity i)}

private theorem continuous_dot (row : J → ℝ) : Continuous (dot row) := by
  unfold dot
  exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

theorem isCompact_region (A : I → J → ℝ) (capacity : I → ℝ)
    (hcolumns : ∀ j, (∑ i, A i j) = 1) : IsCompact (region A capacity) := by
  have heq : region A capacity =
      (⋂ j, {t : J → ℝ | 0 ≤ t j}) ∩ (⋂ i, {t : J → ℝ | multiply A t i ≤ capacity i}) := by
    ext t
    simp [region]
  have hclosed : IsClosed (region A capacity) := by
    rw [heq]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le (continuous_dot (A i)) continuous_const)
  apply (isCompact_Icc (a := (0 : J → ℝ)) (b := fun _ => ∑ i, capacity i)).of_isClosed_subset hclosed
  intro t ht
  have hsum := ((feasible_iff A capacity 0 t hcolumns).mpr ht).2.2
  exact ⟨ht.1, fun j => (Finset.single_le_sum (fun k _ => ht.1 k) (Finset.mem_univ j)).trans hsum⟩

omit [Fintype I] in
theorem region_nonempty (A : I → J → ℝ) (capacity : I → ℝ) (hc : ∀ i, 0 ≤ capacity i) :
    (region A capacity).Nonempty := by
  exact ⟨0, fun _ => le_rfl, fun i => by simpa [multiply, dot] using hc i⟩

/-- The value of the local program, after taking all shared charges into account. -/
noncomputable def value (A : I → J → ℝ) (capacity : I → ℝ) (reward : J → ℝ) : ℝ :=
  sSup (dot reward '' region A capacity)

theorem exists_optimal (A : I → J → ℝ) (capacity : I → ℝ) (reward : J → ℝ)
    (hcolumns : ∀ j, (∑ i, A i j) = 1) (hc : ∀ i, 0 ≤ capacity i) :
    ∃ t ∈ region A capacity, dot reward t = value A capacity reward ∧
      ∀ u ∈ region A capacity, dot reward u ≤ value A capacity reward := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_region A capacity hcolumns).exists_isMaxOn
    (region_nonempty A capacity hc) (continuous_dot reward).continuousOn
  have hGreatest : IsGreatest (dot reward '' region A capacity) (dot reward t) := by
    refine ⟨mem_image_of_mem _ ht, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmax hu
  have hvalue : dot reward t = value A capacity reward := hGreatest.csSup_eq.symm
  exact ⟨t, ht, hvalue, fun u hu => (hmax hu).trans hvalue.le⟩

/-- Forward extraction and arbitrarily accurate admissible reconstruction
identify the supremum and infimum, even when lateral values are unattained. -/
theorem extrema_of_realization {Model : Type*} (price : Model → ℝ)
    (A : I → J → ℝ) (capacity : I → ℝ) (reward : J → ℝ) (spline : ℝ)
    (hcolumns : ∀ j, (∑ i, A i j) = 1) (hc : ∀ i, 0 ≤ capacity i)
    (hforward : ∀ m, ∃ t ∈ region A capacity, price m = spline + dot reward t)
    (hbackward : ∀ t ∈ region A capacity, ∀ ε > 0,
      ∃ m, |price m - (spline + dot reward t)| < ε) :
    sInf (range price) = spline - value A capacity (fun j => -reward j) ∧
      sSup (range price) = spline + value A capacity reward := by
  obtain ⟨upper, hu, hUpper, hUpper_le⟩ := exists_optimal A capacity reward hcolumns hc
  obtain ⟨lower, hl, hLower, hLower_le⟩ := exists_optimal A capacity (fun j => -reward j) hcolumns hc
  have hneg (t : J → ℝ) : dot (fun j => -reward j) t = -dot reward t := by simp [dot]
  have hU : spline + value A capacity reward ∈ upperBounds (range price) := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, hp⟩ := hforward m
    rw [hp]
    exact add_le_add_right (hUpper_le t ht) spline
  have hL : spline - value A capacity (fun j => -reward j) ∈ lowerBounds (range price) := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, hp⟩ := hforward m
    have hh := hLower_le t ht
    rw [hneg] at hh
    linarith
  have hne : (range price).Nonempty := by
    obtain ⟨m, _⟩ := hbackward upper hu 1 (by norm_num)
    exact ⟨_, mem_range_self m⟩
  constructor
  · apply le_antisymm ?_ (le_csInf hne hL)
    by_contra! hlt
    let ε := sInf (range price) - (spline - value A capacity (fun j => -reward j))
    obtain ⟨m, hm⟩ := hbackward lower hl ε (sub_pos.mpr hlt)
    have hmin := csInf_le ⟨_, hL⟩ (mem_range_self m)
    have hsmall := (abs_lt.mp hm).2
    rw [hneg] at hLower
    dsimp [ε] at hsmall
    linarith
  · apply le_antisymm (csSup_le hne hU) ?_
    by_contra! hlt
    let ε := (spline + value A capacity reward) - sSup (range price)
    obtain ⟨m, hm⟩ := hbackward upper hu ε (sub_pos.mpr hlt)
    have hmax := le_csSup ⟨_, hU⟩ (mem_range_self m)
    have hsmall := (abs_lt.mp hm).1
    dsimp [ε] at hsmall
    linarith

end DufetelleMath.Optimization.ButterflyBudget
