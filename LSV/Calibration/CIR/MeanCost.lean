/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MixedBound

/-!
# Inverse and logarithmic mean costs in (6.1)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem log_square {x : ℝ} (hx : 0 < x) : log x ^ 2 ≤ 4*(x+x⁻¹) := by
  have hh (y : ℝ) (hy : 0 < y) (hl : 0 ≤ log y) : log y^2 ≤ 4*y := by
    have hu := log_le_sub_one_of_pos (sqrt_pos_of_pos hy)
    rw [log_sqrt hy.le] at hu
    have hs := pow_le_pow_left₀ hl (show log y ≤ 2*√y by linarith) 2
    rwa [mul_pow,sq_sqrt hy.le,show (2:ℝ)^2 = 4 by norm_num] at hs
  rcases le_total 0 (log x) with h|h
  · linarith [hh x hx h,inv_pos.mpr hx]
  have hi := hh x⁻¹ (inv_pos.mpr hx) (by rw [log_inv]; linarith)
  rw [log_inv,neg_sq] at hi
  linarith

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (w : Inputs ι) (B : Barrier A.P A.U)
  (hp : B.Polynomial) (hw : A.U.mode = .plain)

include hp hw

theorem inverse_cost : (A.M w)⁻¹ ≤ A.I w B / A.P.ν^2 := by
  have hm := A.M_pos w
  have hn := A.P.positive
  rw [inv_le_iff_one_le_mul₀ hm,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hn),one_mul]
  simpa only [mul_comm] using A.inverse_mean_bound w B hp hw

theorem log_cost : log (A.M w)^2 ≤ 4*(A.M w+A.I w B / A.P.ν^2) := by
  linarith only [log_square (A.M_pos w),A.inverse_cost w B hp hw]

theorem time_score_cost {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    |b*log (A.M w)| ≤ ε*A.I w B + ε*A.P.ν^2*A.M w + b^2/(ε*A.P.ν^2) := by
  have hn := A.P.positive
  have hl := (A.log_cost w B hp hw)
  have he := mul_le_mul_of_nonneg_left hl (sq_nonneg (ε*A.P.ν^2))
  rw [mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,show (ε*A.P.ν^2)^2*(4*A.I w B)/A.P.ν^2 =
    4*ε^2*A.P.ν^2*A.I w B by field_simp] at he
  rw [abs_mul,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < ε*A.P.ν^2)]
  have hs := sq_nonneg (2*|b| - ε*A.P.ν^2*|log (A.M w)|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hs
  linarith only [hs,he]

end Stage

end
end LSV.Calibration.CIR
