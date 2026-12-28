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
# Small correlation in moving level coordinates

See docs/MOVING_CORRELATION.md for the analytic estimates.
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.MovingCorrelation

/-- Ratio of square roots used to center the mixed measure.
The variables r,s are square roots of the two normalized means. -/
theorem root_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r * s^2 * (1/r - 1/s) = s / (r+s) * (s^2-r^2) := by
  have hp : 0 < r+s := by positivity
  field_simp
  ring

/-- The factor difference on the annulus above a very small mean. -/
theorem annulus_gap {p q : ℝ} (hp : 3/4 ≤ p) (hq : q ≤ 1/4) :
    1/4 ≤ (p-q)^2 := by
  nlinarith [sq_nonneg (p-q-1/2)]

/-- Pointwise density of the factor dissipation after conjugation
by a square root of the weight with logarithmic slope t. -/
theorem power_product {y : ℝ} (hy : 0 < y) (t d b z p : ℝ) :
    -d*(p-t*z/y)*(p+t*z/y)-2*b*z*(p-t*z/y) =
      -d*p^2 + (d*t^2/y+2*b*t)*z^2/y - 2*b*z*p := by
  field_simp
  ring

/-- A positive inward reserve survives a small power perturbation. -/
theorem inward_power {g b t c : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c)
    (hg : g*t + c ≤ 2*b) : g*t^2 - 2*b*t ≤ -c := by
  linarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_right ht hc]

/-- Joint absorption of the scaled covariance and the price cutoff. -/
theorem mixed_absorption {P Y U H R : ℝ}
    (hu : 0 ≤ U) (hm : 4*H ≤ P + 2*Y + 2*U) (hr : 4*R ≤ P + 4*U) :
    (P+Y)/2 ≤ P+Y-H-R+2*U := by
  linarith

end LSV.Calibration.Comparison.MovingCorrelation
