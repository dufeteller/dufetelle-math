/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ButterflyAtomicMaximum

/-! Explicit values of butterfly programs with two rewards per separated cell. -/

open Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.ButterflyColumns

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype I] [Fintype J] in
private theorem charge_nonnegative (nodes : I → ℝ) (c : ButterflyColumn I)
    (h : c.interior nodes) (i : I) : 0 ≤ c.charge nodes i := by
  have hw := (h.1.trans h.2).le
  have hl := lowerAtomMass_nonneg hw (zero_le_one : (0 : ℝ) ≤ 1) (by simpa using h.2.le)
  have hr := upperAtomMass_nonneg hw (by simpa using h.1.le : nodes c.left * 1 ≤ c.point)
  unfold ButterflyColumn.charge
  apply add_nonneg <;> split <;> first | assumption | exact le_rfl

omit [Fintype I] in
/-- The two columns of a cell may use different lateral rewards but use
exactly the same amounts of each vertex resource. -/
theorem independent_twoColumn_value (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    (hinterior : ∀ j, (columns j).interior nodes) (capacity : I → ℝ) (hc : ∀ i, 0 ≤ capacity i)
    (hdisj : ∀ j k, j ≠ k → Disjoint ({(columns j).left, (columns j).right} : Set I)
      {(columns k).left, (columns k).right}) (reward : J × Bool → ℝ) :
    let A (i : I) (k : J × Bool) := (columns k.1).charge nodes i
    let m (j : J) := individualMass nodes capacity (columns j)
    ButterflyBudget.value A capacity reward = ∑ j, m j * max 0 (max (reward (j, false)) (reward (j, true))) := by
  classical
  let A (i : I) (k : J × Bool) := (columns k.1).charge nodes i
  let m (j : J) := individualMass nodes capacity (columns j)
  let r (j : J) := max 0 (max (reward (j, false)) (reward (j, true)))
  obtain ⟨hm, hcap⟩ := independent_mass_feasible nodes columns hinterior capacity hc hdisj
  have hrow (t : J × Bool → ℝ) (i : I) : multiply A t i =
      ∑ j, (columns j).charge nodes i * (t (j, false) + t (j, true)) := by
    simp [multiply, dot, Fintype.sum_prod_type, A, mul_add, add_comm]
  have hub (t : J × Bool → ℝ) (ht : t ∈ ButterflyBudget.region A capacity) (j : J) :
      t (j, false) + t (j, true) ≤ m j := by
    apply ((columns j).mass_le_iff nodes (hinterior j) capacity _).mp
    have hb (i : I) : (columns j).charge nodes i * (t (j, false) + t (j, true)) ≤ capacity i := by
      refine (Finset.single_le_sum (f := fun k => (columns k).charge nodes i * (t (k, false) + t (k, true)))
        (fun k _ => mul_nonneg (charge_nonnegative nodes (columns k) (hinterior k) i)
          (add_nonneg (ht.1 _) (ht.1 _))) (Finset.mem_univ j)).trans ?_
      rw [← hrow]
      exact ht.2 i
    exact ⟨hb _, hb _⟩
  let best (j : J) : Bool := decide (reward (j, false) ≤ reward (j, true))
  have hbest (j : J) : reward (j, best j) = max (reward (j, false)) (reward (j, true)) := by
    by_cases h : reward (j, false) ≤ reward (j, true)
    · simp [best, h]
    · simp [best, h, max_eq_left (le_of_not_ge h)]
  let alloc (k : J × Bool) : ℝ := if 0 < r k.1 ∧ k.2 = best k.1 then m k.1 else 0
  have ha (k : J × Bool) : 0 ≤ alloc k := by
    unfold alloc
    split
    · exact hm _
    · exact le_rfl
  have hloc (j : J) : alloc (j, false) + alloc (j, true) ≤ m j ∧
      reward (j, false) * alloc (j, false) + reward (j, true) * alloc (j, true) = m j * r j := by
    by_cases h : 0 < r j
    · have hpos : 0 < max (reward (j, false)) (reward (j, true)) := by simpa [r] using h
      have he : reward (j, best j) = r j := (hbest j).trans (max_eq_right hpos.le).symm
      cases hb : best j
      · rw [hb] at he
        simp [alloc, h, hb, he, mul_comm]
      · rw [hb] at he
        simp [alloc, h, hb, he, mul_comm]
    · have he : r j = 0 := le_antisymm (le_of_not_gt h) (le_max_left _ _)
      have hmass : 0 ≤ m j := hm j
      simp [alloc, he, hmass]
  have halloc : alloc ∈ ButterflyBudget.region A capacity := by
    refine ⟨ha, fun i => ?_⟩
    rw [hrow]
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hloc j).1
      (charge_nonnegative nodes (columns j) (hinterior j) i)).trans (hcap i)
  have hv : IsGreatest (dot reward '' ButterflyBudget.region A capacity) (∑ j, m j * r j) := by
    refine ⟨⟨alloc, halloc, ?_⟩, ?_⟩
    · simp only [dot, Fintype.sum_prod_type, Fintype.sum_bool]
      exact Finset.sum_congr rfl fun j _ => (add_comm _ _).trans (hloc j).2
    · rintro _ ⟨t, ht, rfl⟩
      simp only [dot, Fintype.sum_prod_type, Fintype.sum_bool]
      apply Finset.sum_le_sum
      intro j _
      rw [add_comm (reward (j, true) * t (j, true))]
      have hn : 0 ≤ r j := le_max_left _ _
      have hl : reward (j, false) ≤ r j := (le_max_left _ _).trans (le_max_right _ _)
      have hr : reward (j, true) ≤ r j := (le_max_right _ _).trans (le_max_right _ _)
      calc
        _ ≤ r j * t (j, false) + r j * t (j, true) :=
          add_le_add (mul_le_mul_of_nonneg_right hl (ht.1 _)) (mul_le_mul_of_nonneg_right hr (ht.1 _))
        _ = (t (j, false) + t (j, true)) * r j := by ring
        _ ≤ m j * r j := mul_le_mul_of_nonneg_right (hub t ht j) hn
  exact hv.csSup_eq

/-- The possible elementary breakpoints after removing the grid spline. -/
inductive CellBreakpoint
  | jump (size : ℝ)
  | put (scale : ℝ)

/-- The two residual values at the threshold. For a put the two limits agree. -/
noncomputable def CellBreakpoint.reward (a b : ℝ) (kind : CellBreakpoint) (side : Bool) : ℝ :=
  match kind with
  | .jump h => if side then h * (b / (a + b)) else -(h * (a / (a + b)))
  | .put h => -(h * (a * b / (a + b)))

/-- The contribution per unit of mass in the four-strike formula. -/
noncomputable def CellBreakpoint.weight (a b : ℝ) (kind : CellBreakpoint) : ℝ :=
  match kind with
  | .jump h => |h|
  | .put h => |h| * (a * b / (a + b))

theorem CellBreakpoint.weight_nonnegative (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (kind : CellBreakpoint) : 0 ≤ kind.weight a b := by
  cases kind
  · exact abs_nonneg _
  · exact mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg ha.le hb.le) (add_nonneg ha.le hb.le))

private theorem CellBreakpoint.add_reward_max (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (kind : CellBreakpoint) :
    max 0 (max (kind.reward a b false) (kind.reward a b true)) +
      max 0 (max (-(kind.reward a b false)) (-(kind.reward a b true))) = kind.weight a b := by
  cases kind with
  | jump h =>
    have hp : 0 ≤ a / (a + b) := div_nonneg ha.le (add_pos ha hb).le
    have hq : 0 ≤ b / (a + b) := div_nonneg hb.le (add_pos ha hb).le
    simp only [CellBreakpoint.reward, CellBreakpoint.weight, Bool.false_eq_true, ite_false, ite_true, neg_neg]
    by_cases hn : 0 ≤ h
    · have hleft := mul_nonneg hn hp
      have hright := mul_nonneg hn hq
      rw [max_eq_right (by linarith : -(h * (a / (a + b))) ≤ h * (b / (a + b))),
        max_eq_right hright,
        max_eq_left (by linarith : -(h * (b / (a + b))) ≤ h * (a / (a + b))),
        max_eq_right hleft, abs_of_nonneg hn]
      field_simp
      ring
    · have hleft := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hp
      have hright := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hq
      rw [max_eq_left (by linarith : h * (b / (a + b)) ≤ -(h * (a / (a + b)))),
        max_eq_right (neg_nonneg.mpr hleft),
        max_eq_right (by linarith : h * (a / (a + b)) ≤ -(h * (b / (a + b)))),
        max_eq_right (neg_nonneg.mpr hright), abs_of_nonpos (le_of_not_ge hn)]
      field_simp
      ring
  | put h =>
    have hp : 0 ≤ a * b / (a + b) := div_nonneg (mul_nonneg ha.le hb.le) (add_pos ha hb).le
    simp only [CellBreakpoint.reward, CellBreakpoint.weight, max_self, neg_neg]
    calc
      _ = |h * (a * b / (a + b))| := by
        by_cases hh : 0 ≤ h * (a * b / (a + b))
        · rw [max_eq_left (neg_nonpos.mpr hh), max_eq_right hh, zero_add, abs_of_nonneg hh]
        · have hn := le_of_not_ge hh
          rw [max_eq_right (neg_nonneg.mpr hn), max_eq_left hn, add_zero, abs_of_nonpos hn]
      _ = _ := by rw [abs_mul, abs_of_nonneg hp]

omit [Fintype I] in
/-- The two objective extrema have the summed width in Corollary 54.2. -/
theorem independent_threshold_spread (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    (hinterior : ∀ j, (columns j).interior nodes) (capacity : I → ℝ) (hc : ∀ i, 0 ≤ capacity i)
    (hdisj : ∀ j k, j ≠ k → Disjoint ({(columns j).left, (columns j).right} : Set I)
      {(columns k).left, (columns k).right}) (kind : J → CellBreakpoint) :
    let A (i : I) (k : J × Bool) := (columns k.1).charge nodes i
    let a (j : J) := (columns j).point - nodes (columns j).left
    let b (j : J) := nodes (columns j).right - (columns j).point
    let e (k : J × Bool) := (kind k.1).reward (a k.1) (b k.1) k.2
    ButterflyBudget.value A capacity e + ButterflyBudget.value A capacity (fun k => -e k) =
      ∑ j, individualMass nodes capacity (columns j) * (kind j).weight (a j) (b j) := by
  dsimp only
  rw [independent_twoColumn_value nodes columns hinterior capacity hc hdisj,
    independent_twoColumn_value nodes columns hinterior capacity hc hdisj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, (kind j).add_reward_max _ _ (sub_pos.mpr (hinterior j).1) (sub_pos.mpr (hinterior j).2)]

end DufetelleMath.MathematicalFinance.ButterflyColumns
