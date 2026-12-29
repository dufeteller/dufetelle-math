/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingDriftAt

/-! Differentiating a price multiplier in the mixed local current. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {B Q N : ℝ} (d : CIRMovingDriftAt B) {p q : ℝ → ℝ}

theorem cirMovingCovarianceProduct_deriv (hp : ContDiff ℝ 1 p) (x : ℝ) :
    deriv (fun y => d.c y * p y) x + d.c x * p x * q x =
      d.c x * deriv p x + (deriv d.c x + d.c x * q x)*p x := by
  have hc := d.smooth_c.differentiable (by simp) x
  have hm := hp.differentiable (by simp) x
  rw [deriv_fun_mul hc hm]
  ring

theorem cirMovingCovarianceProduct_bound (hp : ContDiff ℝ 1 p)
    (hq : ∀ x, |q x| ≤ Q) (hm : ∀ x, |p x| ≤ N ∧ |deriv p x| ≤ N) :
    ∃ C : ℝ, ∀ x, |d.c x * p x| ≤ C ∧
      |deriv (fun y => d.c y * p y) x + d.c x * p x * q x| ≤ C := by
  refine ⟨max (B*N) (B*N+(B+B*Q)*N),fun x => ?_⟩
  have hc := d.bound_c x
  have hb : |d.c x| ≤ B := (le_add_of_nonneg_right (abs_nonneg _)).trans hc
  have hd : |deriv d.c x| ≤ B := (le_add_of_nonneg_left (abs_nonneg _)).trans hc
  have hn := (abs_nonneg _).trans hb
  constructor
  · rw [abs_mul]
    exact (mul_le_mul hb (hm x).1 (abs_nonneg _) hn).trans (le_max_left _ _)
  · rw [cirMovingCovarianceProduct_deriv d hp x]
    refine le_trans (abs_add_le _ _) (le_trans ?_ (le_max_right _ _))
    rw [abs_mul,abs_mul]
    refine add_le_add (mul_le_mul hb (hm x).2 (abs_nonneg _) hn) ?_
    have he : |deriv d.c x + d.c x * q x| ≤ B+B*Q := by
      refine (abs_add_le _ _).trans (add_le_add hd ?_)
      rw [abs_mul]
      exact mul_le_mul hb (hq x) (abs_nonneg _) hn
    exact mul_le_mul he (hm x).1 (abs_nonneg _) ((abs_nonneg _).trans he)

end DufetelleMath.MathematicalFinance
