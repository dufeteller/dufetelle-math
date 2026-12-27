/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedInterpolation

/-!
# Combining each component of the price flux with the derivative of a mass ratio
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}

variable {s T A B E I X M J L V G F : ℝ}


def shearPrice (A B V : ℝ) := √(3*A*B) + √(A*B) + √(V*B)

theorem flux_loss (hs : 0 < s) (hs' : s ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : 0 < F) (hl : 0 < L) (hm : 0 < M) (hα : 0 < α)
    (hh : F/L ≤ A*min (r/s) (s^(-α))) (hv : F ≤ V)
    (hx : 0 ≤ X) (he : 1 ≤ E) (hu : X ≤ E) (hj : J^2*M/L ≤ 3*E) :
    F/L*(|J| + √(r*(L/M)*X) + L/√M)*√(B*X*(M/F)/s) ≤
      shearPrice A B V*s^sourcePower α*E := by
  have hp := one_pos.trans_le he
  have hc := hf.trans_le hv
  obtain ⟨h₁,h₂⟩ := rate_interpolate hs hr hr' ha hh
  have h₃ : F/s ≤ V * (s^sourcePower α)^2 := by
    have hu := one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (neg_nonpos.mpr hα.le)
    rw [power_square hs,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hv.trans (le_mul_of_one_le_right hc.le hu)) hs.le
  let G := √(B*X*(M/F)/s)
  have hg : G^2 = B*X*(M/F)/s := sq_sqrt (by positivity)
  have hJ : F/L * |J| * G ≤ √(3*A*B)*s^sourcePower α*E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hg,sq_abs,mul_pow,mul_pow,sq_sqrt (by positivity)]
    have he := mul_le_mul (mul_le_mul h₁ hu hx (by positivity))
      (mul_le_mul_of_nonneg_left hj hb) (by positivity) (by positivity)
    convert he using 1 <;> field_simp
  have hX : F/L*√(r*(L/M)*X)*G ≤ √(A*B)*s^sourcePower α*E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hg,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity)]
    have he := mul_le_mul h₂ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) hb)
      (by positivity) (by positivity)
    convert he using 1 <;> field_simp
  have hM : F/L*(L/√M)*G ≤ √(V*B)*s^sourcePower α*E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hg,div_pow L,sq_sqrt hm.le,mul_pow,mul_pow,sq_sqrt (by positivity)]
    have he := mul_le_mul h₃ (mul_le_mul_of_nonneg_left
      (hu.trans (by nlinarith only [he] : E ≤ E^2)) hb) (by positivity) (by positivity)
    convert he using 1 <;> field_simp
  unfold shearPrice
  change _ * G ≤ _
  linarith only [hJ,hX,hM]

end Truncated
end
end LSV.Calibration.CIR
