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

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Scalar estimates for cumulative point-start comparison

The analytical assumptions and the passage to path laws are detailed
in docs/POINT_CUMULATIVE.md.
-/

open scoped RealInnerProductSpace
set_option autoImplicit false

namespace LSV.Calibration.Comparison.PointCumulative

/-- Adding a nonnegative factor-independent part to the multiplier
preserves the section reserve. -/
theorem affine_reserve {a b k n p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : k * n ≤ p) (hq : k * n ≤ q) :
    (a + b) * k * n ≤ a * p + b * q := by
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- Preserve the actual multiplication coefficient on the complement
of the smooth projection. -/
theorem projection_reserve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A K : E →L[ℝ] E) (l h : E) {c err : ℝ}
    (hl : c * ‖l‖^2 ≤ ⟪l,A l + K l⟫)
    (ha : ⟪l,A h⟫ = ⟪h,A l⟫)
    (hm : -err ≤ ⟪l,A h⟫)
    (hk : -err ≤ ⟪h,K l⟫)
    (ht : -err ≤ ⟪l + h,K h⟫) :
    c * ‖l‖^2 + ⟪h,A h⟫ - 4 * err ≤ ⟪l + h,A (l + h) + K (l + h)⟫ := by
  rw [map_add, map_add]
  simp only [inner_add_left, inner_add_right] at hl ht ⊢
  linarith

/-- A small integral operator permits a nonmonotone factor profile. -/
theorem kernel_reserve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x a k : E) {m r : ℝ} (ha : m * ‖x‖^2 ≤ ⟪x,a⟫)
    (hk : ‖k‖ ≤ r * ‖x‖) :
    (m - r) * ‖x‖^2 ≤ ⟪x,a + k⟫ := by
  have h := (abs_le.mp (abs_real_inner_le_norm x k)).1
  rw [inner_add_right]
  linarith [mul_le_mul_of_nonneg_left hk (norm_nonneg x)]

/-- The covariance only spends the complement's price reserve and
the factor reserve. -/
theorem covariance_gap {k X Y : ℝ} (hk : 0 ≤ k) :
    (1 - k) * (X^2 + Y^2) ≤ X^2 + Y^2 - 2 * k * X * Y := by
  linarith [mul_nonneg hk (sq_nonneg (X - Y))]

/-- Scalar absorption after the low and high frequency estimates.
The last term on the right is a multiple of the primitive energy. -/
theorem absorb {c D E L B : ℝ} (hd : 0 ≤ D)
    (he : 0 ≤ E) (hl : 0 ≤ L)
    (hb : B^2 ≤ L * E * D) :
    c^2 * D ≤ 2 * c * (c * D - B) + L * E := by
  rcases hd.eq_or_lt with h | h
  · have hz : B = 0 := by
      rw [← h, mul_zero] at hb
      nlinarith
    rw [← h, hz]
    nlinarith [mul_nonneg hl he]
  · apply le_of_mul_le_mul_left _ h
    linarith [sq_nonneg (c * D - B)]


/-- Pointwise compensation in the normalized Volterra primitive. -/
theorem log_slope_square (f z : ℝ) :
    f * (f - z) = (f - z / 2)^2 - z^2 / 4 := by ring

/-- At the right side of the CDF cut the primitive runs backwards. -/
theorem right_anchor (v f left right : ℝ) :
    v*f-left+(left+right) = v*f+right := by ring

/-- Quantitative reserve for the norm of the half primitive.
The argument applies in particular to each restricted L² interval. -/
theorem half_primitive_reserve {E : Type*} [NormedAddCommGroup E]
    (h u : E) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (hb : ‖u‖ ≤ t * ‖h‖) :
    (1-t)/(1+t) * ‖h+u‖^2 ≤ ‖h‖^2 - ‖u‖^2 := by
  have ha : ‖h+u‖ ≤ (1+t)*‖h‖ := by
    linarith [norm_add_le h u]
  have hs := mul_self_le_mul_self (norm_nonneg u) hb
  have hw := mul_self_le_mul_self (norm_nonneg (h+u)) ha
  have hp : 0 < 1+t := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_left hs hp.le]

/-- Combine the two endpoint estimates on either side of a cut. -/
theorem cut_reserve {a b x y c : ℝ} (ha : c*x ≤ a) (hb : c*y ≤ b) :
    c*(x+y) ≤ a+b := by linarith


/-- The mean component is the only one affected by the CDF. -/
theorem centered_primitive (a m s H : ℝ) :
    a-H*m = (a-s*m)+(s-H)*m := by ring

/-- Sharp scalar loss when combining the zero-mean primitive with
the deviation of the tilted distribution from uniform. -/
theorem centered_loss {z a b x y : ℝ} (hz : 0 ≤ z)
    (hu : z ≤ a*x+b*y) :
    z^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  linarith [mul_self_le_mul_self hz hu, sq_nonneg (a*y-b*x)]

/-- Use the centered primitive on a normed space with a bound on
the squared input norm and the section operator. -/
theorem centered_reserve {E : Type*} [NormedAddCommGroup E]
    (h u : E) {t a b x y : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (hz : 2*‖u‖ ≤ a*x+b*y)
    (hg : (a^2+b^2)*(x^2+y^2) ≤ 4*(t*‖h‖)^2) :
    (1-t)/(1+t) * ‖h+u‖^2 ≤ ‖h‖^2 - ‖u‖^2 := by
  apply half_primitive_reserve h u ht hu
  have hs := centered_loss (by positivity : 0 ≤ 2*‖u‖) hz
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt)
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity : 0 ≤ t*‖h‖) hlt)
      (by positivity : 0 ≤ t*‖h‖))
  linarith

end LSV.Calibration.Comparison.PointCumulative
