/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finite sums on successor grids

The full-grid telescoping identity extends Mathlib's interval sum to include
the empty grid. It applies to any additive commutative group.
-/

open scoped BigOperators

namespace LSV

/-- The sum of successive differences on a finite grid equals the difference
between its final and initial values. -/
theorem sum_fin_successor_sub {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 1) → G) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have telescope := Fin.sum_Iic_sub (⊤ : Fin (n + 1)) f
    rw [Finset.Iic_top] at telescope
    simpa only [Fin.top_eq_last, Fin.succ_last] using telescope

end LSV
