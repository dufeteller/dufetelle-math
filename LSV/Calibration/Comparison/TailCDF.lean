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

/-- Weighted cost of the mean before dividing by the two positive reserves. -/
theorem split_mean {a b l u Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * l^2 + b * u^2 ≤ Q) :
    a * b * (l + u)^2 ≤ (a + b) * Q := by
  linarith [sq_nonneg (a * l - b * u), mul_le_mul_of_nonneg_left h (add_nonneg ha hb)]

/-- The lower primitive boundary term survives at every power above two.
Here r is the reciprocal of the lower exponent. -/
theorem power_hardy {X Y B l r : ℝ}
    (parts : 2 * B = l^2 + Y)
    (young : 2 * B ≤ 2 * r * X + Y / 2) :
    (1 - 2 * r) * X + l^2 / 2 ≤ X - B := by
  linarith

/-- Absorption of a truncated pairing with an additive tail error. -/
theorem truncated_pair {c D P J H E : ℝ} (hc : 0 < c) (hd : 0 ≤ D)
    (gap : c * D ≤ P + E) (cross : P ≤ J + H)
    (bound : H^2 ≤ D * J) (hj : 0 ≤ J) :
    c^2 * D ≤ (2 * c + 1) * J + 2 * c * E := by
  have hh : 2 * c * H ≤ c^2 * D + J := by
    rcases hd.eq_or_lt with h | h
    · have hzero : H = 0 := by
        rw [← h, zero_mul] at bound
        nlinarith
      rw [hzero, ← h]
      simp only [mul_zero, zero_add]
      exact hj
    · apply le_of_mul_le_mul_left _ h
      linarith [sq_nonneg (c * D - H)]
  have hu : c * D ≤ J + H + E := by linarith
  linarith [mul_le_mul_of_nonneg_left hu hc.le]

/-- At the level cutoff R squared the spatial cost and discarded tail
have identical scaling exponents. -/
theorem cutoff_exponents {p q : ℝ} (h : 7 + 2 * q < 4 * p) :
    -1 + 2 * (q + 2 - (2 * p - 2)) = 3 + 2 * (q + 2 - 2 * p) ∧
    3 + 2 * (q + 2 - 2 * p) < 0 := by
  constructor <;> linarith

/-- The lower log primitive exchanges the tilted CDF for the original
CDF. The cross term integrates to half the squared initial trace. -/
theorem log_tail_exchange (h g : ℝ) :
    (h - g)^2 = (h + g)^2 - 4 * h * g := by ring

/-- Completing the square in the two boundary traces. -/
theorem trace_square (l u a : ℝ) :
    (l^2 + u^2) / 2 + a * (l + u) * l =
      (l + (a - 1) * (l + u) / 2)^2 +
      ((1 + a)^2 - 2 * a^2) * (l + u)^2 / 4 := by ring

/-- Gap in the joint derivative and trace variables. The signed
functional T has squared norm bounded by B. -/
theorem signed_trace_gap {l u a X T B gap : ℝ}
    (hX : 0 ≤ X) (hB : 0 ≤ B)
    (ht : T^2 ≤ B * X) (hb : B + 2 * a^2 + gap ≤ (1 + a)^2) :
    (l + (a - 1) * (l + u) / 2)^2 + gap * (l + u)^2 / 4 ≤
      X + (l^2 + u^2) / 2 + (l + u) * (a * l + T) := by
  by_cases hx : 0 < X
  · have hs : 0 ≤ X + (l + u) * T + B * (l + u)^2 / 4 := by
      apply le_of_mul_le_mul_left _ hx
      linarith [sq_nonneg (2 * X + (l + u) * T),
        mul_le_mul_of_nonneg_right ht (sq_nonneg (l + u))]
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (l + u))]
  · have hz : X = 0 := by linarith
    have hu : T = 0 := by rw [hz, mul_zero] at ht; nlinarith
    rw [hz, hu]
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (l + u)),
      mul_nonneg hB (sq_nonneg (l + u))]

/-- The linear lower CDF bound and the tangent bound for the upper
log moment leave a uniform gap. -/
theorem moment_margin {M a L U Z : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a)
    (hl : L ≤ M * a) (hu : U ≤ 3 * M * (Z + a) / 8 - M^2 / 100)
    (hz : 3 * Z ≤ 8 * M) :
    L + U + M^2 / 100 ≤ (M + a)^2 := by
  linarith [mul_le_mul_of_nonneg_left hz hm, mul_nonneg hm ha, sq_nonneg a]

end LSV.Calibration.Comparison.TailCDF
