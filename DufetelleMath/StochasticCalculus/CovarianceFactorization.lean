/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Real.Sqrt

/-! Covariance density identities for the factor-first representation. -/

set_option autoImplicit false

namespace LSV

/-- The factor-first diffusion rows reproduce the three original covariance
entries. -/
theorem factor_first_covariance (k η ρ : ℝ) (hρ : ρ^2 ≤ 1) :
    (k * ρ)^2 + (k * Real.sqrt (1 - ρ^2))^2 = k^2 ∧
    (k * ρ) * η + (k * Real.sqrt (1 - ρ^2)) * 0 = k * η * ρ ∧
    η^2 + (0 : ℝ)^2 = η^2 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hρ)
  constructor
  · calc
      _ = k^2 * (ρ^2 + (Real.sqrt (1 - ρ^2))^2) := by ring
      _ = _ := by rw [hs]; ring
  · constructor <;> ring

/-- A fixed correlation gap bounds the denominator in the rotation. -/
theorem factor_first_rotation_gap (ρ r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (h : |ρ| ≤ r) :
    0 < Real.sqrt (1 - r^2) ∧ Real.sqrt (1 - r^2) ≤ Real.sqrt (1 - ρ^2) := by
  have hp : 0 < 1 - r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr₁) (show 0 < 1 + r by linarith)]
  have hsq : ρ^2 ≤ r^2 := by
    rw [← sq_abs ρ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r + |ρ| by positivity)]
  exact ⟨Real.sqrt_pos.2 hp, Real.sqrt_le_sqrt (by linarith)⟩

/-- For unit clocks and original cross density `ρ`, the coefficients of
`(dW - ρ dB)/sqrt(1-ρ²)` have unit clock and zero cross density with `B`. -/
theorem factor_first_orthogonal_density (ρ : ℝ) (hρ : |ρ| < 1) :
    let g := Real.sqrt (1 - ρ^2)
    let a := 1 / g
    let b := -ρ / g
    a^2 + 2 * a * b * ρ + b^2 = 1 ∧ a * ρ + b = 0 := by
  have hsq : ρ^2 < 1 := by
    rw [← sq_abs ρ]
    nlinarith [mul_pos (sub_pos.mpr hρ) (show 0 < 1 + |ρ| by positivity)]
  have hp := sub_pos.mpr hsq
  have hg := Real.sqrt_pos.2 hp
  have hgs := Real.sq_sqrt hp.le
  dsimp only
  constructor
  · field_simp
    linarith only [hgs]
  · ring

end LSV
