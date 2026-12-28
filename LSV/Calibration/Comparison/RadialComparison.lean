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
# Boundary estimates for the square-root factor comparison

The analytical application is developed in docs/RADIAL_COMPARISON.md.
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.RadialComparison

/-- Numerator of the drift of the regularized square root, with the
common denominator (r² + e)^(3/2). -/
theorem regularized_drift (r e s k b : ℝ) :
    (s^2 + 2*k + 2*r*b) * (r^2 + e) / 2 - r^2*s^2 / 2 =
      (k + r*b) * (r^2 + e) + e*s^2/2 := by
  ring

/-- Positive singular drift when the original boundary drift exceeds
one quarter of the squared diffusion multiplier. -/
theorem boundary_gap {m sigma : ℝ} (h : sigma^2 < 4*m) :
    0 < (m - (sigma/2)^2) / 2 := by
  linarith

/-- After integration by parts the signed singular drift controls
the inverse-radius energy up to a bounded weight derivative. -/
theorem radial_reserve {k L u z err : ℝ} (hk : 0 ≤ k)
    (he : err ≤ k * L * u * z) :
    k * z^2 / 2 - k * L^2 * u^2 / 2 ≤ k * z^2 - err := by
  linarith [mul_nonneg hk (sq_nonneg (z - L*u))]

/-- A small price commutator spends only a fixed fraction of the
two available dissipations. -/
theorem radial_commutator {a b e y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : e^2 ≤ a*b) :
    2 * e*y*z ≤ a*y^2 + b*z^2 := by
  by_cases hp : 0 < a
  · apply le_of_mul_le_mul_left _ hp
    linarith [sq_nonneg (a*y - e*z), mul_le_mul_of_nonneg_right he (sq_nonneg z)]
  · have hz : a = 0 := by linarith
    have hu : e = 0 := by rw [hz, zero_mul] at he; nlinarith
    rw [hz, hu]
    nlinarith [mul_nonneg hb (sq_nonneg z)]

/-- Replacing the metric by a compactly supported correction preserves
half the price reserve at sufficiently small operator error. -/
theorem cutoff_reserve {p q c err N : ℝ} (hn : 0 ≤ N)
    (hp : c*N ≤ p) (hq : p - q ≤ err*N) (he : 2*err ≤ c) :
    c*N/2 ≤ q := by
  linarith [mul_le_mul_of_nonneg_right he hn]

end LSV.Calibration.Comparison.RadialComparison
