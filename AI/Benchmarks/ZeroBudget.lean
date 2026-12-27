/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DiscreteGronwall

open scoped BigOperators

/-- Adding a second nonnegative error does not weaken the zero-source result. -/
example (u v : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ k ≤ N, 0 ≤ u k) (hv : ∀ k ≤ N, 0 ≤ v k)
    (recurrence : ∀ k ≤ N, u k + v k ≤ c * ∑ j ∈ Finset.range k, (u j + v j)) :
    ∀ k ≤ N, u k = 0 ∧ v k = 0 := by
  intro k hk
  have bound := DufetelleMath.Analysis.finite_discrete_gronwall_exp (fun j => u j + v j) N 0 c le_rfl hc
    (by simpa only [zero_add] using recurrence) k hk
  rw [zero_mul] at bound
  constructor
  · exact le_antisymm (by linarith [hv k hk]) (hu k hk)
  · exact le_antisymm (by linarith [hu k hk]) (hv k hk)
