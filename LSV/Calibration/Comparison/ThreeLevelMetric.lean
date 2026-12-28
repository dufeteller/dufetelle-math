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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Common quadratic forms for three ordered multiplier levels

The coordinates are the low and high masses after a diagonal scaling.
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.ThreeLevelMetric

/-- Elimination of the middle mass in each of the two outer vertices. -/
theorem outer_vertices (x y r s : ℝ) :
    x - (x + r * (-x-y) + r*s*y) = r * (x - (s-1)*y) ∧
    r*s*y - (x + r * (-x-y) + r*s*y) = (r-1)*x + r*y := by
  constructor <;> ring

/-- Four times the determinant of the symmetrized upper triangular vertex.
The upper off-diagonal entry is negative. -/
theorem shear_det (b s u : ℝ) :
    4 * (s - b * u) - ((1 + s) * b - u)^2 =
      4 * s * (1 - b^2) - (u - (s - 1) * b)^2 := by
  ring

/-- The lower triangular vertex has a positive off-diagonal entry. -/
theorem lower_det (b r u : ℝ) :
    4 * r * (1 + b * u) - (u + (1 + r) * b)^2 =
      4 * r * (1 - b^2) - (u - (r - 1) * b)^2 := by
  ring

/-- The diagonal vertex bounds the allowed off-diagonal correlation. -/
theorem middle_det (b D : ℝ) :
    4 * D - ((1 + D) * b)^2 = 4 * D * (1 - b^2) - (D - 1)^2 * b^2 := by
  ring

/-- Converting a positive determinant into a positive quadratic pairing. -/
theorem positive_shear {b s u x y : ℝ}
    (hd : ((1 + s) * b - u)^2 < 4 * (s - b * u))
    (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < x * (x - u * y) + b * (x * (s * y) + y * (x - u * y)) + y * (s * y) := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hne.resolve_right (not_not.mpr hy)
    subst y
    simpa [pow_two] using (sq_pos_of_ne_zero hx)
  · have hp := mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hy)
    linarith only [hp, sq_nonneg (2 * x + ((1 + s) * b - u) * y)]

/-- A common diagonal scaling satisfying the two strict shear bounds.
Here A and B denote their respective half-widths. -/
theorem choose_scale {b A B : ℝ} (hb : 0 ≤ b) (hu : b < 1)
    (ha : 0 < A) (hc : 0 < B) (h : 1 < (b + A) * (b + B)) :
    ∃ k : ℝ, 0 < k ∧ |k - b| < A ∧ |1 / k - b| < B := by
  have aux : ∀ a c : ℝ, 0 < a → 0 < c → b + a ≤ 1 →
      1 < (b + a) * (b + c) → ∃ k : ℝ, 0 < k ∧ |k - b| < a ∧ |1 / k - b| < c := by
    intro a c h₃ h₄ hl hm
    have ht : 1 / (b + c) < b + a := (div_lt_iff₀ (by positivity : 0 < b + c)).mpr hm
    obtain ⟨k, hk, hk'⟩ := exists_between (max_lt_iff.mpr ⟨(show b < b + a by linarith), ht⟩)
    obtain ⟨hkb, hkc⟩ := max_lt_iff.mp hk
    have hp := hb.trans_lt hkb
    have hi : 1 / k < b + c := by
      rw [div_lt_iff₀ hp, mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < b + c)).mp hkc
    have hj : 1 ≤ 1 / k := (le_div_iff₀ hp).mpr (by linarith)
    exact ⟨k, hp, abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt (b + A) 1 with hA | hA
  · exact aux A B ha hc hA h
  rcases le_or_gt (b + B) 1 with hB | hB
  · obtain ⟨k, hk, hka, hkb⟩ := aux B A hc ha hB (by rwa [mul_comm])
    exact ⟨1 / k, by positivity, hkb, by simpa only [one_div, inv_inv] using hka⟩
  exact ⟨1, one_pos, abs_lt.mpr ⟨by linarith, by linarith⟩,
    by rw [div_one]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end LSV.Calibration.Comparison.ThreeLevelMetric
