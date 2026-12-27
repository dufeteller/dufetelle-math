/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Tactic

/-! Two compatible calibrated witnesses give a lower bound on the
error of any price or risk inferred from their common observations. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The gap between two disjoint certified value intervals forces
at least half the gap in absolute error on one of the two models. -/
theorem modelRisk_error_ge_half_interval_gap {p₁ p₂ u₁ l₂ : ℝ}
    (h₁ : p₁ ≤ u₁) (h₂ : l₂ ≤ p₂) (estimate : ℝ) :
    (l₂-u₁)/2 ≤ |p₁-estimate| ∨ (l₂-u₁)/2 ≤ |p₂-estimate| := by
  by_contra! h
  have hFirst : estimate-p₁ ≤ |p₁-estimate| := by
    simpa only [neg_sub] using neg_le_abs (p₁-estimate)
  have hSecond : p₂-estimate ≤ |p₂-estimate| := le_abs_self _
  linarith only [h.1,h.2,hFirst,hSecond,h₁,h₂]

/-- A reported value depending on a market only has the same value on
two witnesses with equal observations. The same lower bound applies
to prices or to a single chosen risk component. -/
theorem modelRisk_market_estimator_lower_bound {Model Quotes : Type*}
    (quotes : Model → Quotes) (value : Model → ℝ) (reported : Quotes → ℝ)
    {m₁ m₂ : Model} {u₁ l₂ : ℝ} (hSame : quotes m₁ = quotes m₂)
    (h₁ : value m₁ ≤ u₁) (h₂ : l₂ ≤ value m₂) :
    ∃ m, quotes m = quotes m₁ ∧ (l₂-u₁)/2 ≤ |value m-reported (quotes m)| := by
  rcases modelRisk_error_ge_half_interval_gap h₁ h₂ (reported (quotes m₁)) with h | h
  · exact ⟨m₁,rfl,h⟩
  · exact ⟨m₂,hSame.symm,by rw [← hSame]; exact h⟩

end DufetelleMath.MathematicalFinance
