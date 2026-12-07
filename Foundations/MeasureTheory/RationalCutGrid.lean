import Foundations.MeasureTheory.HalfOpenCellColumns
import Foundations.MeasureTheory.HalfOpenCellIntegral

/-! A rational increasing grid with half-open cells and an unbounded last cell. -/

open scoped BigOperators

namespace DufetelleMath.MeasureTheory

/-- An ordered rational grid starting at zero. Every cut starts a physical cell. -/
structure RationalCutGrid (n : ℕ) where
  cut : Fin (n + 1) → ℚ
  zero : cut 0 = 0
  increasing : StrictMono cut

namespace RationalCutGrid

variable {n : ℕ} (g : RationalCutGrid n)

/-- An endpoint belongs to the cell starting there. The last cell is unbounded. -/
def cell (i : Fin (n + 1)) : HalfOpenCell ℚ where
  lower := g.cut i
  upper := if h : i.val + 1 < n + 1 then some (g.cut ⟨i.val + 1, h⟩) else none
  lower_lt_upper u hu := by
    split at hu
    · simp only [Option.mem_some_iff] at hu
      subst u
      apply g.increasing
      exact Nat.lt_succ_self _
    · simp at hu

private theorem next_upper {i j : Fin (n + 1)} (h : i < j) :
    ∃ hj : i.val + 1 < n + 1, (g.cell i).upper = some (g.cut ⟨i.val + 1, hj⟩) ∧
      (⟨i.val + 1, hj⟩ : Fin (n + 1)) ≤ j := by
  have hle : i.val + 1 ≤ j.val := h
  have hj : i.val + 1 < n + 1 := hle.trans_lt j.isLt
  exact ⟨hj, by simp [cell, hj], hle⟩

private theorem cell_eq_of_mem {x : ℝ} {i j : Fin (n + 1)}
    (hi : x ∈ (g.cell i).toReal) (hj : x ∈ (g.cell j).toReal) : i = j := by
  have not_lt (i j : Fin (n + 1)) (h : i < j)
      (hi : x ∈ (g.cell i).toReal) (hj : x ∈ (g.cell j).toReal) : False := by
    obtain ⟨hnext, hu, hle⟩ := g.next_upper h
    have hu' : ((g.cell i).toReal).upper = some (g.cut ⟨i.val + 1, hnext⟩ : ℝ) := by
      simp [HalfOpenCell.toReal, hu]
    have hcut : (g.cut ⟨i.val + 1, hnext⟩ : ℝ) ≤ (g.cut j : ℝ) := by
      exact_mod_cast g.increasing.monotone hle
    exact (not_lt_of_ge (hcut.trans hj.1)) (hi.2 _ (by simp [hu']))
  exact le_antisymm (le_of_not_gt fun h => not_lt j i h hj hi)
    (le_of_not_gt fun h => not_lt i j h hi hj)

private theorem exists_cell (x : ℝ) (hx : 0 ≤ x) : ∃ i, x ∈ (g.cell i).toReal := by
  classical
  let choices := Finset.univ.filter fun i : Fin (n + 1) => (g.cut i : ℝ) ≤ x
  have h0 : (0 : Fin (n + 1)) ∈ choices := by
    simp [choices, g.zero, hx]
  let i := choices.max' ⟨0, h0⟩
  have hmem : (g.cut i : ℝ) ≤ x := (Finset.mem_filter.mp (choices.max'_mem ⟨0, h0⟩)).2
  refine ⟨i, hmem, ?_⟩
  intro u hu
  by_cases hn : i.val + 1 < n + 1
  · have hh : u = (g.cut ⟨i.val + 1, hn⟩ : ℝ) := by
      exact (by simpa [HalfOpenCell.toReal, cell, hn] using hu : (g.cut ⟨i.val + 1, hn⟩ : ℝ) = u).symm
    subst u
    apply lt_of_not_ge
    intro hle
    have hnext : (⟨i.val + 1, hn⟩ : Fin (n + 1)) ∈ choices :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hnot : ¬ (⟨i.val + 1, hn⟩ : Fin (n + 1)) ≤ i := Nat.not_succ_le_self _
    exact hnot (choices.le_max' _ hnext)
  · simp [HalfOpenCell.toReal, cell, hn] at hu

/-- Casting the rational cells gives an actual partition of all nonnegative prices. -/
noncomputable def partition : HalfOpenPartition (Fin (n + 1)) where
  cell i := (g.cell i).toReal
  nonnegative i := by
    change (0 : ℝ) ≤ (g.cut i : ℝ)
    have h := g.increasing.monotone (Fin.zero_le i)
    rw [g.zero] at h
    exact_mod_cast h
  unique_cell x hx := by
    obtain ⟨i, hi⟩ := g.exists_cell x hx
    exact ⟨i, hi, fun j hj => g.cell_eq_of_mem hj hi⟩

end RationalCutGrid

end DufetelleMath.MeasureTheory
