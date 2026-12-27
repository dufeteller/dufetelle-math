/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DiscreteGronwall

/-! Scale a finite growth estimate independently of any stochastic model. -/

open scoped BigOperators

namespace DufetelleMath.Examples

/-- A zero source budget forces every nonnegative error to vanish. -/
theorem error_eq_zero_of_zero_budget (u : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hu₀ : ∀ k ≤ N, 0 ≤ u k)
    (hu : ∀ k ≤ N, u k ≤ c * ∑ j ∈ Finset.range k, u j) :
    ∀ k ≤ N, u k = 0 := by
  intro k hk
  have bound := DufetelleMath.Analysis.finite_discrete_gronwall_exp u N 0 c le_rfl hc
    (by simpa only [zero_add] using hu) k hk
  rw [zero_mul] at bound
  exact le_antisymm bound (hu₀ k hk)

end DufetelleMath.Examples
