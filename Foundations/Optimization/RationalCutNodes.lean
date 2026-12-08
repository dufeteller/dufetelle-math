import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic

/-! Order properties of a finite rational grid starting at zero. -/

open Set

namespace DufetelleMath.MeasureTheory

/-- An ordered rational grid starting at zero. Every cut starts a physical cell. -/
structure RationalCutGrid (n : ℕ) where
  cut : Fin (n + 1) → ℚ
  zero : cut 0 = 0
  increasing : StrictMono cut

namespace RationalCutGrid

variable {n : ℕ} (g : RationalCutGrid n)

/-- All grid nodes are nonnegative. -/
theorem cut_nonnegative (i : Fin (n + 1)) : 0 ≤ g.cut i := by
  have h := g.increasing.monotone (Fin.zero_le i)
  rwa [g.zero] at h

/-- The closed segments between successive nodes cover the grid interval. -/
theorem exists_adjacent (g : RationalCutGrid (n + 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (g.cut (Fin.last (n + 1)) : ℝ)) :
    ∃ i : Fin (n + 1), t ∈ Icc (g.cut i.castSucc : ℝ) (g.cut i.succ : ℝ) := by
  let candidates := Finset.univ.filter fun i : Fin (n + 2) => (g.cut i : ℝ) ≤ t
  have hzero : (0 : Fin (n + 2)) ∈ candidates := by simp [candidates, g.zero, ht.1]
  let i := candidates.max' ⟨0, hzero⟩
  have hi : (g.cut i : ℝ) ≤ t := (Finset.mem_filter.mp (candidates.max'_mem ⟨0, hzero⟩)).2
  have hmax : ∀ j, (g.cut j : ℝ) ≤ t → j ≤ i := fun j hj =>
    candidates.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  generalize i = k at hi hmax
  cases k using Fin.lastCases with
  | last =>
    have he := le_antisymm ht.2 hi
    refine ⟨Fin.last n, ?_⟩
    rw [Fin.succ_last, he]
    exact ⟨Rat.cast_le.mpr (g.increasing.monotone (Fin.le_last _)), le_rfl⟩
  | cast j =>
    refine ⟨j, hi, le_of_not_ge ?_⟩
    intro hj
    exact (not_le_of_gt Fin.castSucc_lt_succ) (hmax j.succ hj)

end RationalCutGrid

end DufetelleMath.MeasureTheory
