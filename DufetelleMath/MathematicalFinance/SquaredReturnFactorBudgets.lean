/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Rational bounds for the factor moments in the published variance examples. -/

namespace DufetelleMath.MathematicalFinance

private def expPartial (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 16, x^j / j.factorial

private def expTail (x : ℚ) : ℚ :=
  x^16 * (17 / (Nat.factorial 16 * 16 : ℚ))

/-- Exact rational lower bound on the real exponential for inputs in [0,4]. -/
def squaredReturnExpLower (x : ℚ) : ℚ :=
  (expPartial (x/4))^4

/-- Exact rational upper bound on the real exponential for inputs in [0,4]. -/
def squaredReturnExpUpper (x : ℚ) : ℚ :=
  (expPartial (x/4) + expTail (x/4))^4

theorem squaredReturnExp_bounds (x : ℚ) (hx : 0 ≤ x) (h4 : x ≤ 4) :
    (squaredReturnExpLower x : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ (squaredReturnExpUpper x : ℝ) := by
  let y := (x : ℝ) / 4
  have h0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h4' : (x : ℝ) ≤ 4 := by exact_mod_cast h4
  have hy : 0 ≤ y := by positivity
  have hy' : y ≤ 1 := by dsimp only [y]; linarith
  have lo := Real.sum_le_exp_of_nonneg hy 16
  have hi := Real.exp_bound' hy hy' (n := 16) (by decide)
  have hp : 0 ≤ ∑ j ∈ Finset.range 16, y ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have he : Real.exp (x : ℝ) = (Real.exp y)^4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [y]
    ring
  rw [he]
  constructor
  · unfold squaredReturnExpLower expPartial
    push_cast
    exact pow_le_pow_left₀ hp lo 4
  · unfold squaredReturnExpUpper expPartial expTail
    push_cast
    apply pow_le_pow_left₀ (Real.exp_nonneg _) _ 4
    norm_num1 at hi ⊢
    simpa only [y,div_eq_mul_inv,mul_assoc] using hi

/-- The rational upper bound on the product of the two moment budgets
for the normalized exp–OU factor. -/
def squaredReturnExpOUProductUpper (z : ℚ) : ℚ :=
  (squaredReturnExpUpper (6*z) - 4*squaredReturnExpLower (3*z) +
    6*squaredReturnExpUpper z - 3) * squaredReturnExpUpper (10*z)

/-- The printed fourth-moment formula is nonnegative for nonnegative variance. -/
theorem expOUFourthMoment_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ Real.exp (6*z) - 4*Real.exp (3*z) + 6*Real.exp z - 3 := by
  let y := Real.exp z - 1
  have hy : 0 ≤ y := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz)
  have h6 : Real.exp (6*z) = Real.exp z ^ 6 := by simpa using Real.exp_nat_mul z 6
  have h3 : Real.exp (3*z) = Real.exp z ^ 3 := by simpa using Real.exp_nat_mul z 3
  rw [h6,h3]
  have he : Real.exp z ^ 6 - 4 * Real.exp z ^ 3 + 6 * Real.exp z - 3 =
      y^6 + 6*y^5 + 15*y^4 + 16*y^3 + 3*y^2 := by
    dsimp only [y]
    ring
  rw [he]
  positivity

/-- The exact exponential moment product is below the rational estimate. -/
theorem expOUMomentProduct_le_rational (z : ℚ) (hz : 0 ≤ z) (hz' : z ≤ 2/5) :
    (Real.exp (6*(z : ℝ)) - 4*Real.exp (3*(z : ℝ)) + 6*Real.exp (z : ℝ) - 3) *
      Real.exp (10*(z : ℝ)) ≤ (squaredReturnExpOUProductUpper z : ℝ) := by
  have hE6 := (squaredReturnExp_bounds (6*z) (by positivity) (by linarith)).2
  have hE3 := (squaredReturnExp_bounds (3*z) (by positivity) (by linarith)).1
  have hEz := (squaredReturnExp_bounds z hz (by linarith)).2
  have hE10 := (squaredReturnExp_bounds (10*z) (by positivity) (by linarith)).2
  push_cast at hE6 hE3 hE10
  unfold squaredReturnExpOUProductUpper
  push_cast
  have hA : Real.exp (6*(z : ℝ)) - 4*Real.exp (3*(z : ℝ)) + 6*Real.exp (z : ℝ) - 3 ≤
      (squaredReturnExpUpper (6*z) : ℝ) - 4 * (squaredReturnExpLower (3*z) : ℝ) +
        6 * (squaredReturnExpUpper z : ℝ) - 3 := by linarith
  exact mul_le_mul hA hE10 (Real.exp_nonneg _)
    ((expOUFourthMoment_nonneg (show 0 ≤ (z : ℝ) by exact_mod_cast hz)).trans hA)

end DufetelleMath.MathematicalFinance
