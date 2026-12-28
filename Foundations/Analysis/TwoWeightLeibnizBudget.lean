/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Uniform Leibniz estimates with different top derivatives at the two weights. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_leibnizSum_le (term : ℕ → ℕ → E) (k : ℕ) {C : ℝ}
    (h : ∀ d ≤ k, ‖term d (k-d)‖ ≤ C) :
    ‖∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • term d (k-d)‖ ≤ (2 : ℝ)^k*C := by
  calc
    _ ≤ ∑ d ∈ Finset.range (k+1), ‖(k.choose d : ℝ) • term d (k-d)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ)*C := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (h d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      have he : (∑ d ∈ Finset.range (k+1), (k.choose d : ℝ)) = (2 : ℝ)^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [he]

/-- At the light weight the highest scalar derivatives leave at most
one price derivative on the state in the Leibniz sum. -/
theorem norm_lightLeibnizSum_le (term : ℕ → ℕ → E) {s k : ℕ} (hk : k ≤ s+1)
    {C₀ C₁ : ℝ}
    (hlow : ∀ d ≤ k, d < s → ‖term d (k-d)‖ ≤ C₀)
    (hhigh : ∀ d ≤ k, s ≤ d → k-d ≤ 1 → ‖term d (k-d)‖ ≤ C₁) :
    ‖∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • term d (k-d)‖ ≤ (2 : ℝ)^k*max C₀ C₁ := by
  refine norm_leibnizSum_le term k fun d hd => ?_
  rcases Nat.lt_or_ge d s with hs | hs
  · exact (hlow d hd hs).trans (le_max_left _ _)
  · exact (hhigh d hd hs (by omega)).trans (le_max_right _ _)

/-- At the heavy weight the highest scalar derivative appears only with
the undifferentiated state. -/
theorem norm_heavyLeibnizSum_le (term : ℕ → ℕ → E) {s k : ℕ} (hk : k ≤ s)
    {C₀ C₁ : ℝ}
    (hlow : ∀ d ≤ k, d < s → ‖term d (k-d)‖ ≤ C₀)
    (hhigh : ‖term s 0‖ ≤ C₁) :
    ‖∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • term d (k-d)‖ ≤ (2 : ℝ)^k*max C₀ C₁ := by
  refine norm_leibnizSum_le term k fun d hd => ?_
  rcases Nat.lt_or_ge d s with hs | hs
  · exact (hlow d hd hs).trans (le_max_left _ _)
  · have hds : d = s := by omega
    have hkd : k-d = 0 := by omega
    rw [hkd,hds]
    exact hhigh.trans (le_max_right _ _)

end DufetelleMath.Analysis
