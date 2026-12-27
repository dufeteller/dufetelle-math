/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TruncatedLimit

/-!
# Pointwise interpolation of the two reciprocal bounds in Lemma 4
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Flux
variable {p r s ε E D X H J B a : ℝ}


/-- The factor 2 allows both adjacent radii in a single estimate. -/
theorem interpolate (hp : 2 < p) (hr : 0 < r) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hi : D ≤ 4*E) (hu : D ≤ 2/r) (J : ℝ) :
    (r^(1/p)*|J|)^2 * D ≤ 4*E + 2*|J|^p := by
  let z := r^(1/p)*|J|
  have hz : 0 ≤ z := by unfold z; positivity
  rcases le_total z 1 with h|h
  · have hh : z^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left hd hh).trans (hi.trans (le_add_of_nonneg_right (by positivity)))
  have hh : z^2 ≤ z^p := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h (by norm_num; linarith)
  have heq : z^p = r*|J|^p := by
    unfold z
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hr.le,
      one_div,inv_mul_cancel₀ (by linarith : p ≠ 0),Real.rpow_one]
  rw [heq] at hh
  refine (mul_le_mul hh hu hd (by positivity)).trans ?_
  rw [show r*|J|^p * (2/r) = 2*|J|^p by field_simp]
  exact le_add_of_nonneg_left (by positivity)

theorem derivative_payment (hp : 2 < p) (hr : 0 < r) (hε : 0 < ε) (he : 0 ≤ E)
    (hd : 0 < D) (hi : D ≤ 4*E) (hu : D ≤ 2/r)
    (hx : r*X^2 ≤ 2*H*E*D) (J : ℝ) :
    |√r * r^(1/p) * J * X| ≤ ε*(2*H+4)*E + (2*ε/ε^p)*|J|^p := by
  let w := r^(1/p)*|J/ε|
  have hi' : w^2*D ≤ 4*E + 2*|J/ε|^p := interpolate hp hr he hd.le hi hu _
  have hx' : (√r*|X|)^2 ≤ 2*H*E*D := by rw [mul_pow,sq_sqrt hr.le,sq_abs]; exact hx
  have ha : w*(√r*|X|) ≤ 2*H*E + (4*E + 2*|J/ε|^p) := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [sq_nonneg (w*D-√r*|X|),sq_nonneg (w*D),sq_nonneg (√r*|X|),
      hx',mul_le_mul_of_nonneg_right hi' hd.le]
  have hb := mul_le_mul_of_nonneg_left ha hε.le
  unfold w at hb
  rw [abs_div,abs_of_pos hε,Real.div_rpow (abs_nonneg _) hε.le] at hb
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ r^(1/p) by positivity)]
  convert hb using 1
  · field_simp
  ring

theorem value_payment (hε : 0 < ε) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hx : |X| ≤ a * √E) (B : ℝ) :
    |B*X| ≤ a * (ε*E + 1/ε*B^2) := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  have hi := sq_nonneg (ε*√E-|B|)
  rw [sub_sq,mul_pow,sq_sqrt he,sq_abs] at hi
  field_simp
  nlinarith only [hi,mul_nonneg (mul_nonneg hε.le (abs_nonneg B)) (sqrt_nonneg E)]

end Flux

end
end LSV.Calibration.CIR
