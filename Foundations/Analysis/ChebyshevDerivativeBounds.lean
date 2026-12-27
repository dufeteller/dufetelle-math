/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic

/-! Supremum bounds for Chebyshev derivatives on the real unit interval. -/

open Polynomial Polynomial.Chebyshev Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The order-two derivative attains its uniform upper bound at one. -/
theorem chebyshev_second_derivative_eval_one (n : ℕ) :
    (derivative^[2] (T ℝ (n : ℤ))).eval 1 = ((n : ℝ)^4-(n : ℝ)^2)/3 := by
  have h := iterate_derivative_T_eval_one_recurrence (R := ℝ) (n : ℤ) 1
  rw [Function.iterate_one, derivative_T_eval_one] at h
  norm_num at h
  change (derivative (derivative (T ℝ (n : ℤ)))).eval 1 = _
  nlinarith only [h]

/-- The derivative of order `r` has uniform bound `n^(2*r)`,
including the constant mode and order zero. -/
theorem abs_chebyshev_iterate_derivative_le (n r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(derivative^[r] (T ℝ (n : ℤ))).eval x| ≤ (n : ℝ)^(2*r) := by
  refine (abs_iterate_derivative_T_real_le (n : ℤ) r hx).trans ?_
  induction r with
  | zero => simp
  | succ r ih =>
    let v := (derivative^[r] (T ℝ (n : ℤ))).eval 1
    let w := (derivative^[r+1] (T ℝ (n : ℤ))).eval 1
    have hv : 0 ≤ v := (abs_nonneg v).trans (abs_iterate_derivative_T_real_le (n : ℤ) r (by norm_num))
    have hw : 0 ≤ w := (abs_nonneg w).trans (abs_iterate_derivative_T_real_le (n : ℤ) (r+1) (by norm_num))
    have hrec : (2*(r : ℝ)+1)*w = ((n : ℝ)^2-(r : ℝ)^2)*v := by
      simpa only [Int.cast_natCast] using iterate_derivative_T_eval_one_recurrence (R := ℝ) (n : ℤ) r
    calc
      w ≤ (2*(r : ℝ)+1)*w := le_mul_of_one_le_left hw (by linarith [Nat.cast_nonneg (α := ℝ) r])
      _ = ((n : ℝ)^2-(r : ℝ)^2)*v := hrec
      _ ≤ (n : ℝ)^2*v := mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hv
      _ ≤ (n : ℝ)^2*(n : ℝ)^(2*r) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (n : ℝ)^(2*(r+1)) := by rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]

end DufetelleMath.Analysis
