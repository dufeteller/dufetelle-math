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
# Inverse level pairing without a pointwise upper bound on the levels

See docs/UNBOUNDED_LEVEL.md for the two spatial estimates.
-/

open scoped RealInnerProductSpace
set_option autoImplicit false

namespace LSV.Calibration.Comparison.UnboundedLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection in the line of d retains the signed covariance term. -/
theorem signed_product (a b d : E) :
    2 * ⟪a,d⟫ * ⟪d,b⟫ ≤ (‖a‖ * ‖b‖ + ⟪a,b⟫) * ‖d‖^2 := by
  let w := (2 * ⟪a,d⟫) • d - (‖d‖^2) • a
  have hw : ‖w‖ = ‖d‖^2 * ‖a‖ := by
    have hs : ‖w‖^2 = (‖d‖^2 * ‖a‖)^2 := by
      unfold w
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm d a, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have hn : 0 ≤ ‖d‖^2 * ‖a‖ := by positivity
    rcases lt_trichotomy ‖w‖ (‖d‖^2 * ‖a‖) with h | h | h
    · have hp := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos (norm_nonneg w)
        ((norm_nonneg w).trans_lt h))
      linarith
    · exact h
    · have hp := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hn (hn.trans_lt h))
      linarith
  have h := (le_abs_self ⟪w,b⟫).trans (abs_real_inner_le_norm w b)
  rw [hw] at h
  unfold w at h
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
  linarith

/-- Pairing after multiplying the inverse-level metric by both means.
a and b are the weighted centered vectors in the reference estimate. -/
theorem inverse_level_gap (a b d : E) {m M gap pairing : ℝ}
    (hm : ⟪a,b⟫ = M - m)
    (hg : ‖a‖ * ‖b‖ + gap ≤ M + m)
    (he : pairing = M * ‖d‖^2 - ⟪a,d⟫ * ⟪d,b⟫) :
    gap * ‖d‖^2 ≤ 2 * pairing := by
  have h := signed_product a b d
  rw [hm] at h
  linarith [mul_le_mul_of_nonneg_right hg (sq_nonneg ‖d‖)]

/-- A second spatial estimate pays a lower-order cost in the base norm. -/
theorem second_spatial_gap {M X Y Z pairing : ℝ}
    (he : M * pairing = X^2 - Z) (hz : Z ≤ X * Y) :
    X^2 ≤ 2 * M * pairing + Y^2 := by
  linarith [sq_nonneg (X - Y)]

end LSV.Calibration.Comparison.UnboundedLevel
