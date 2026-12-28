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
# Scalar algebra for the logarithmic mixed term
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.LogCorrelation

/-- Differentiating the lower primitive changes the first-order
coefficient from k - 1 to 2 k - 1. -/
theorem derivative_split (k j p r : ℝ) :
    r + k*p + (k-1)*(p+k*j) =
      r + (2*k-1)*p + k*(k-1)*j := by ring

/-- Endpoint traces in the signed square, for a general lower power. -/
theorem trace_block (k l u a n : ℝ) :
    (k-1/2)*l^2 + u^2/2 + (l+u)*a*l - (l+u)^2*n/4 =
      (l + (a-1)*(l+u)/2)^2 + (k-1)*l^2 +
      ((1+a)^2 - 2*a^2 - n)*(l+u)^2/4 := by ring

/-- Completing the square keeps unit coefficient on the principal
derivative and moves the CDF into a lower-order correction. -/
theorem complete_square (x s h : ℝ) :
    x^2 + s*x*h = (x+s*h/2)^2 - s^2*h^2/4 := by ring

/-- The factor cost required by the principal mixed derivative. -/
theorem sector_reserve {q r k g b z : ℝ} (hg : 0 ≤ g)
    (hr : r^2 ≤ q) (hq : q*(2*k-1)^2*g ≤ k*(2*b-k*g))
    (v : ℝ) :
    r^2*g*(v^2 + (2*k-1)^2*z^2) ≤
      q*g*v^2 + k*(2*b-k*g)*z^2 := by
  linarith [mul_le_mul_of_nonneg_right hr
    (show 0 ≤ g*(v^2+(2*k-1)^2*z^2) by positivity),
    mul_le_mul_of_nonneg_right hq (sq_nonneg z)]

/-- Absorption when the mixed product has a strict margin. -/
theorem strict_gap {a b k : ℝ} (hk : 0 ≤ k) :
    (1-k)*(a^2+b^2) ≤ a^2+b^2-2*k*a*b := by
  linarith [mul_nonneg hk (sq_nonneg (a-b))]

end LSV.Calibration.Comparison.LogCorrelation
