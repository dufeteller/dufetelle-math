/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Perturbing an unbounded multiplier in cumulative factor coordinates
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.ProfilePerturbation

/-- Subtract two normalized flux numerators after splitting the
derivative integral on either side of the CDF argument. -/
theorem split_secant (v u d l r a b G H : ℝ) :
    ((v+u)*d - (l+a) + H*((l+a)+(r+b))) -
      (v*d - l + G*(l+r)) =
    u*d - (1-H)*a + H*b + (H-G)*(l+r) := by
  ring

/-- A relative perturbation of a positive tilt changes a normalized
partial mass by at most four times the relative error times that mass. -/
theorem tilt_bound {m n x y e : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (he : 0 ≤ e) (hu : e ≤ 1/2)
    (hn : |n-m| ≤ e*m) (hy : |y-x| ≤ e*x) :
    |y/n - x/m| ≤ 4*e*(x/m) := by
  have hn' : m/2 ≤ n := by nlinarith [(abs_le.mp hn).1]
  have hp : 0 < n := by linarith
  have h : |y*m-x*n| ≤ 4*e*x*n := by
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hy).1 hm.le
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hy).2 hm.le
    have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hx
    have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hx
    have h₅ := mul_le_mul_of_nonneg_left hn' (mul_nonneg he hx)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hid : y/n - x/m = (y*m-x*n)/(n*m) := by
    field_simp <;> ring
  rw [hid, abs_div, abs_of_pos (mul_pos hp hm)]
  rw [div_le_iff₀ (mul_pos hp hm)]
  have heq : 4*e*(x/m)*(n*m) = 4*e*x*n := by field_simp <;> ring
  rwa [heq]

/-- A squared error estimate in the reciprocal weight preserves
half the coercivity, including the mean direction S. -/
theorem preserve_gap {X S P R c : ℝ} (hx : 0 ≤ X) (hc : 0 < c)
    (hp : c*(X+S^2) ≤ P) (hr : 4*R^2 ≤ c^2*X*(X+S^2)) :
    c/2*(X+S^2) ≤ P+R := by
  have hu : 4*R^2 ≤ (c*(X+S^2))^2 := by
    linarith [mul_nonneg (sq_nonneg (c*S)) (show 0 ≤ X+S^2 by positivity)]
  have hn : 0 ≤ c*(X+S^2) := by positivity
  by_contra! h
  have h1 : 0 < -2*R - c*(X+S^2) := by linarith
  have h2 : 0 < -2*R + c*(X+S^2) := by linarith
  linarith [mul_pos h1 h2]

end LSV.Calibration.Comparison.ProfilePerturbation
