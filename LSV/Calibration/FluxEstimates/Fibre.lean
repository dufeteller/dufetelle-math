/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LSV.FluxEstimates

-- Pure pointwise decomposition; integrability belongs in the caller.
theorem normalized_sub_identity (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    a/A-b/B = (a-b)/A+b*(B-A)/(A*B) := by
  field_simp [hA, hB] <;> ring

theorem normalized_sub_bound (a b A B : ℝ) (hb : 0 ≤ b)
    (hA : 0 < A) (hB : 0 < B) :
    |a/A-b/B| ≤ |a-b| /A+b*|B-A| /(A*B) := by
  rw [normalized_sub_identity a b A B hA.ne' hB.ne']
  calc
    |(a-b)/A+b*(B-A)/(A*B)| ≤ |(a-b)/A| +|b*(B-A)/(A*B)| := abs_add_le _ _
    _ = _ := by simp only [abs_div, abs_mul, abs_of_nonneg hb, abs_of_pos hA, abs_of_pos hB]

theorem marginal_decomposition (q₁ q₂ a b : ℝ) :
    q₁*a-q₂*b = q₁*(a-b)+(q₁-q₂)*b := by ring

theorem marginal_pointwise_bound (q₁ q₂ a b : ℝ) (hq : 0 ≤ q₁) (hb : 0 ≤ b) :
    |q₁*a-q₂*b| ≤ q₁*|a-b| +|q₁-q₂| *b := by
  rw [marginal_decomposition]
  calc
    |q₁*(a-b)+(q₁-q₂)*b| ≤ |q₁*(a-b)| +|(q₁-q₂)*b| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hb]

theorem normalized_min_bound (q D A M L : ℝ) (hq : 0 < q) (hM : 0 < M)
    (hA : A = q*M) (h₁ : L ≤ 2*q) (h₂ : L ≤ 2*q*(D/A)) :
    L ≤ 2*min q (D/M) := by
  have h : q*(D/A) = D/M := by
    rw [hA]; field_simp [hq.ne', hM.ne']
  rw [mul_assoc, h] at h₂
  rcases le_total q (D/M) with hqD | hDq
  · rwa [min_eq_left hqD]
  · rwa [min_eq_right hDq]

end LSV.FluxEstimates
