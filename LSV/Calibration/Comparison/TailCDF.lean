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
# Weighted cumulative estimates for levels in the positive half-line

The scalar bounds are used in docs/TAIL_CDF.md.
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.TailCDF

/-- Hardy's estimate retaining the lower boundary mass at the cut.
X and Y are squared norms of the difference and its primitive. -/
theorem lower_hardy {X Y B l : ℝ} (parts : 2 * B = l^2 + 3 * Y)
    (young : 2 * B ≤ 2 * X / 3 + 3 * Y / 2) :
    X / 3 + l^2 / 2 ≤ X - B := by
  linarith

/-- The upper primitive contributes a positive boundary term. -/
theorem upper_boundary {Y B u : ℝ} (parts : 2 * B = u^2 + 2 * Y)
    (hy : 0 ≤ Y) : u^2 / 2 ≤ B := by
  linarith

/-- Effective norm of the signed mean functional on the two pieces. -/
theorem mean_cost {X Z l u : ℝ} (hl : 3 * l^2 ≤ X) (hu : 2 * u^2 ≤ Z) :
    15 * (l + u)^2 ≤ 16 * (X / 3 + Z + (l^2 + u^2) / 2) := by
  linarith [sq_nonneg (3 * l - 5 * u)]

/-- Absorption given a uniform margin in the tilted CDF bound. -/
theorem absorb_mean {S T E Q t : ℝ} (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (he : E ≤ Q) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hs : 15 * S^2 ≤ 16 * Q) (hb : 16 * T^2 ≤ 15 * t^2 * E) :
    (1 - t) * E ≤ Q + S * T := by
  have ha := mul_le_mul hs hb (by positivity : 0 ≤ 16 * T^2) (by positivity : 0 ≤ 16 * Q)
  have hc : (S*T)^2 ≤ (t*Q)^2 := by
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ t^2 * Q by positivity)]
  have hd : -(t*Q) ≤ S*T := by
    by_contra! h
    have hi : 0 < t*Q - S*T := by linarith [mul_nonneg ht hQ]
    linarith [mul_pos (sub_pos.mpr h) hi]
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)]

end LSV.Calibration.Comparison.TailCDF
