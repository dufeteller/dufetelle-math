/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.SpecialFunctions.Exponential
/-! Resolvents controlled by factorial estimates on operator powers. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A factorial power bound gives a two-sided inverse for the identity
plus an operator, with the exponential norm bound. -/
theorem exists_resolvent_of_factorial_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (r : ℝ)
    (hPow : ∀ n : ℕ, ‖A^n‖ ≤ r^n/(Nat.factorial n : ℝ)) :
    ∃ S : E →L[ℝ] E, (1+A)*S = 1 ∧ S*(1+A) = 1 ∧ ‖S‖ ≤ Real.exp r := by
  let S := ∑' n : ℕ, (-A)^n
  have hn (n : ℕ) : ‖(-A)^n‖ ≤ r^n/(Nat.factorial n : ℝ) := by
    rw [norm_neg_pow]
    exact hPow n
  have hExp : HasSum (fun n : ℕ => r^n/(Nat.factorial n : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have hSum : Summable (fun n : ℕ => (-A)^n) := Summable.of_norm_bounded hExp.summable hn
  refine ⟨S, ?_, ?_, tsum_of_norm_bounded hExp hn⟩
  · simpa only [sub_neg_eq_add] using hSum.one_sub_mul_tsum_pow
  · simpa only [sub_neg_eq_add] using hSum.tsum_pow_mul_one_sub

end DufetelleMath.Analysis
