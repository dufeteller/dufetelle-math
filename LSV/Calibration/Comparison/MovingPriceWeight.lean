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
# Moving level cutoff for calibrated laws

See docs/MOVING_PRICE_WEIGHT.md for the two price sections and
the upper bound on the derivative of the energy.
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.MovingPriceWeight

/-- If the competing mean is small compared with the reference mean,
the signed mean difference has a uniform lower bound. -/
theorem separated_mean {m n h : ℝ} (hh : 0 ≤ h) (hn : h ≤ n)
    (hm : 2*m ≤ h) : h^2 ≤ 4*(n-m)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 2*(n-m)-h by linarith)
    (show 0 ≤ 2*(n-m)+h by linarith)]

/-- The two tilted CDFs each take values in the unit interval. -/
theorem cdf_square {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) : (u-v)^2 ≤ u+v := by
  nlinarith [mul_nonneg hu hv]

/-- Comparison when the competing normalized mean is bounded below.
N is the lower weighted flux square, D the derivative energy and
S the difference of the two means. -/
theorem near_flux {m h N D S K : ℝ} (hh : 0 ≤ h) (hm : h ≤ m)
    (hn : 0 ≤ N) (he : m^2*N ≤ D + K*S^2) :
    h*m*N ≤ D + K*S^2 := by
  have hp := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (hh.trans hm) hn)
  linarith

/-- In the separated case the first moment bound suffices. -/
theorem far_flux {m n h N : ℝ} (hh : 0 ≤ h) (hn : h ≤ n)
    (hm : 2*m ≤ h) (he : m*N ≤ 2) :
    h^2*(m*N) ≤ 8*(n-m)^2 := by
  linarith [separated_mean hh hn hm, mul_le_mul_of_nonneg_left he (sq_nonneg h)]

/-- The derivative of the lower weight is twice its logarithmic
scale derivative times the weight. -/
theorem weight_product (z b p f u : ℝ) :
    (b^2 * f + 2*b*p*u)*z = b^2*f*z + 2*b*p*u*z := by ring

/-- Absorb the signed price derivative with a half price reserve. -/
theorem absorb_scale {E P K H : ℝ} (hp : 0 ≤ P) (he : 0 ≤ E)
    (hk : 0 ≤ K) (hb : H^2 ≤ K*E*P) :
    2*H ≤ P + K*E := by
  by_contra! h
  have hu : 0 ≤ P + K*E := add_nonneg hp (mul_nonneg hk he)
  have hv : 0 < 2*H + (P + K*E) := add_pos_of_pos_of_nonneg (hu.trans_lt h) hu
  linarith [mul_pos (sub_pos.mpr h) hv, sq_nonneg (P - K*E)]

end LSV.Calibration.Comparison.MovingPriceWeight
