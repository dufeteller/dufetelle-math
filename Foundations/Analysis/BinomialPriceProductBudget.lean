/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Combining the bounds of the terms in a finite Leibniz sum. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A common norm bound on the pairs of derivative factors gives a binomial bound for the Leibniz sum. -/
theorem norm_sum_range_binomial_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (u : ℕ → E) {B : ℝ} (hB : ∀ i ≤ k, ‖u i‖ ≤ B) :
    ‖∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • u i‖ ≤ (2 : ℝ)^k*B := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), ‖(k.choose i : ℝ) • u i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hB i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

end DufetelleMath.Analysis
