/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPairedPureSource

/-! Uniform scalar pair estimate for the pure currents on a moving variance scale. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

noncomputable def cirMovingPureSourceBudget (n : ℕ) (M : ℝ) :=
  max 0 (cirMovingPureSourceBound hν hr n M 1 1)

theorem cirMovingPureSourceBudget_nonneg (n : ℕ) (M : ℝ) :
    0 ≤ cirMovingPureSourceBudget hν hr n M := le_max_left _ _

private theorem scalePure (k : ℕ) {M L z p : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    cirFirstOrderFibreBudget k M M (L*z) + cirFirstOrderFibreBudget k M M (L*p) ≤
      (cirFirstOrderFibreBudget k M M (L*1) + cirFirstOrderFibreBudget k M M (L*1))*max z p := by
  have aux (x : ℝ) (hx : x ≤ max z p) :
      cirFirstOrderFibreBudget k M M (L*x) ≤ cirFirstOrderFibreBudget k M M (L*1)*max z p := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx hL) hM) (show (0:ℝ) ≤ 2^k by positivity)
    simp only [cirFirstOrderFibreBudget,mul_one,add_mul,mul_assoc]
    exact add_le_add h h
  rw [add_mul]
  exact add_le_add (aux z (le_max_left _ _)) (aux p (le_max_right _ _))

theorem cirMovingPureSourceBound_le (n : ℕ) {M z p : ℝ} (hM : 0 ≤ M)
    (hz : 0 ≤ z) (hp : 0 ≤ p) :
    cirMovingPureSourceBound hν hr n M z p ≤ cirMovingPureSourceBudget hν hr n M * max z p := by
  have h : 0 ≤ max z p := le_max_of_le_left hz
  have hm := le_max_right 0 (cirMovingPureSourceBound hν hr n M 1 1)
  exact max_le
    ((scalePure (n+1) hM (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hm) h))
    ((scalePure n hM (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hm) (le_max_of_le_right hp)))

end DufetelleMath.MathematicalFinance
