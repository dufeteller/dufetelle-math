/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalCertificate
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp

/-!
# Shared butterfly mass budgets

The constraints A t ≤ q of V13, Theorem 54.1 count every use of a
butterfly vertex, including uses from adjacent cells. Every column
consumes one unit of total mass. Primal and dual witnesses are checked
in exact rational arithmetic.
-/

open scoped BigOperators

namespace DufetelleMath.Optimization.ButterflyBudget

variable {I J R : Type*} [Fintype I] [Fintype J]

/-- Optimization over nonnegative masses using the specified resource capacities. -/
def problem [AddCommMonoid R] (A : I → J → R) (capacity : I → R) (reward : J → R) :
    LinearProblem I J R where
  matrix := A
  rows i := ⟨none, some (capacity i)⟩
  objective := reward
  massBudget := ∑ i, capacity i

theorem feasible_iff [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : I → J → R) (capacity : I → R) (reward x : J → R)
    (hcolumns : ∀ j, (∑ i, A i j) = 1) :
    (problem A capacity reward).Feasible x ↔
      (∀ j, 0 ≤ x j) ∧ (∀ i, multiply A x i ≤ capacity i) := by
  constructor
  · intro h
    exact ⟨h.1, fun i => (h.2.1 i).2⟩
  · rintro ⟨hx, hcap⟩
    refine ⟨hx, fun i => ⟨trivial, hcap i⟩, ?_⟩
    change (∑ j, x j) ≤ ∑ i, capacity i
    calc
      _ = ∑ i, multiply A x i := by
        symm
        simp only [multiply, dot]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hcolumns, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcap i

/-- The nonnegative dual prices of the butterfly resources. -/
def dual (capacity multiplier : I → ℚ) : UpperCertificate I ℚ :=
  ⟨multiplier, fun i => multiplier i * capacity i, 0⟩

/-- Verify a primal vector and a matching rational dual bound at its value. -/
def verifyOptimum (A : I → J → ℚ) (capacity : I → ℚ) (reward x : J → ℚ)
    (multiplier : I → ℚ) : Bool :=
  (problem A capacity reward).verifyFeasible x &&
    (problem A capacity reward).verifyUpper (dual capacity multiplier) (dot reward x)

/-- A verified certificate is an optimum among all real vectors with the same capacities.
Column sums give precisely the total-mass constraint required by the verifier. -/
theorem verifyOptimum_sound_real {A : I → J → ℚ} {capacity : I → ℚ} {reward x : J → ℚ}
    {multiplier : I → ℚ} (h : verifyOptimum A capacity reward x multiplier = true)
    (hcolumns : ∀ j, (∑ i, A i j) = 1) :
    let AR : I → J → ℝ := fun i j => A i j
    let xR : J → ℝ := fun j => x j
    let qR : I → ℝ := fun i => capacity i
    let eR : J → ℝ := fun j => reward j
    ((∀ j, 0 ≤ xR j) ∧ (∀ i, multiply AR xR i ≤ qR i)) ∧
      ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → (∀ i, multiply AR y i ≤ qR i) →
        dot eR y ≤ dot eR xR := by
  obtain ⟨hf, hu⟩ := Bool.and_eq_true_iff.mp h
  have hfR := ((problem A capacity reward).verifyFeasible_eq_true x).mp hf
  have hfc := (feasible_iff A capacity reward x hcolumns).mp hfR
  have hcolR (j : J) : (∑ i, (A i j : ℝ)) = 1 := by exact_mod_cast hcolumns j
  refine ⟨⟨fun j => Rat.cast_nonneg.mpr (hfc.1 j), ?_⟩, ?_⟩
  · intro i
    have hi := hfc.2 i
    unfold multiply dot at hi
    change (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (capacity i : ℝ)
    exact_mod_cast hi
  · intro y hy hc
    let p := problem A capacity reward
    have hfeas := (feasible_iff (fun i j => (A i j : ℝ)) (fun i => (capacity i : ℝ))
      (fun j => (reward j : ℝ)) y hcolR).mpr ⟨hy, hc⟩
    have hp : p.toReal.Feasible y := by
      refine ⟨hy, hfeas.2.1, ?_⟩
      change (∑ j, y j) ≤ ((∑ i, capacity i : ℚ) : ℝ)
      rw [Rat.cast_sum]
      exact hfeas.2.2
    have hbound := p.verifyUpper_sound_real hu hp
    have hcast : ((dot reward x : ℚ) : ℝ) = dot (fun j => (reward j : ℝ)) (fun j => (x j : ℝ)) := by
      unfold dot
      push_cast
      rfl
    exact hbound.trans_eq hcast

/-- The available mass in a cell with two independent endpoint capacities,
where a and b are the distances from the threshold to the left and right knots. -/
noncomputable def availableMass (a b leftCapacity rightCapacity : ℝ) : ℝ :=
  min (((a + b) / b) * leftCapacity) (((a + b) / a) * rightCapacity)

theorem resource_constraints_iff_le_availableMass {a b qL qR mass : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (b / (a + b) * mass ≤ qL ∧ a / (a + b) * mass ≤ qR) ↔
      mass ≤ availableMass a b qL qR := by
  have hp := add_pos ha hb
  have hl : qL / (b / (a + b)) = ((a + b) / b) * qL := by
    field_simp
  have hr : qR / (a / (a + b)) = ((a + b) / a) * qR := by
    field_simp
  rw [availableMass, le_min_iff,
    mul_comm (b / (a + b)) mass, mul_comm (a / (a + b)) mass,
    ← le_div_iff₀ (div_pos hb hp), ← le_div_iff₀ (div_pos ha hp), hl, hr]

/-- Disjoint endpoint resources permit simultaneous maximization in every cell. -/
theorem independent_cells_maximum {C : Type*} [Fintype C]
    (cap reward : C → ℝ) (hcap : ∀ c, 0 ≤ cap c) (hreward : ∀ c, 0 ≤ reward c) :
    IsGreatest {v : ℝ | ∃ mass : C → ℝ, (∀ c, 0 ≤ mass c ∧ mass c ≤ cap c) ∧
        (∑ c, reward c * mass c) = v} (∑ c, reward c * cap c) := by
  refine ⟨⟨cap, fun c => ⟨hcap c, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨mass, hm, rfl⟩
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hm c).2 (hreward c)

/-- The reward spread across a digital threshold is its absolute jump per unit of mass. -/
theorem digital_column_reward_spread {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (jump : ℝ) :
    max (jump * (b / (a + b))) (-jump * (a / (a + b))) -
      min (jump * (b / (a + b))) (-jump * (a / (a + b))) = |jump| := by
  rw [max_sub_min_eq_abs, abs_sub_comm]
  congr 1
  have hn := (add_pos ha hb).ne'
  field_simp
  ring

/-- The put kink's absolute deviation from the knot chord at the strike. -/
theorem put_column_reward_spread {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (scale : ℝ) :
    |scale * (b / (a + b) * a)| = |scale| * (a * b / (a + b)) := by
  rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hb.le (add_pos ha hb).le) ha.le)]
  rw [div_mul_eq_mul_div, mul_comm b a]

end DufetelleMath.Optimization.ButterflyBudget
