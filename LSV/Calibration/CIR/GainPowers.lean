/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainError

/-!
# Interpolation at the conjugate exponent in the two gain estimates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le loss loss_ge)
namespace Gain
variable {ν s p : ℝ} {m n j : ℕ}

variable {r L M I u X d E A N a v : ℝ}


def dual (p : ℝ) := 1-1/p

theorem dual_range (hp : 2 < p) : dual p ∈ Ico (1/2:ℝ) 1 := by
  have ha := delta_pos hp
  have hb : 0 < 1/p := one_div_pos.mpr (by linarith)
  unfold delta at ha
  unfold dual
  constructor <;> linarith

theorem dual_pos (hp : 2 < p) : 0 < dual p :=
  lt_of_lt_of_le (by norm_num) (dual_range hp).1

theorem conjugate (hp : 2 < p) (hA : 0 < A) (hv : |v|^p ≤ A) :
    |v| * A^dual p ≤ A := by
  have h : 0 < p := by linarith
  have he := rpow_le_rpow (by positivity) hv (one_div_pos.mpr h).le
  rw [← rpow_mul (abs_nonneg v),mul_one_div_cancel h.ne',rpow_one] at he
  refine (mul_le_mul_of_nonneg_right he (rpow_nonneg hA.le (dual p))).trans_eq ?_
  rw [← rpow_add hA,dual,show 1/p+(1-1/p)=1 by ring,rpow_one]

theorem edge_gain (hp : 2 < p) (hr : 0 < r) (hA : 0 < A) (hN : 0 < N)
    (hI : 0 ≤ I) (hi : I ≤ N*A) (hu : u ∈ Icc (0:ℝ) 1) (he : u ≤ r^ν*A) :
    √(r*I*u) ≤ r^eta ν p * √N * A^dual p := by
  have hd := delta_pos hp
  have hs : √u ≤ (r^ν*A)^delta p := by
    rw [sqrt_eq_rpow]
    refine le_trans ?_ (rpow_le_rpow hu.1 he hd.le)
    exact rpow_le_rpow_of_exponent_ge_of_imp hu.1 hu.2
      (by unfold delta; linarith [one_div_pos.mpr (by linarith : 0 < p)]) (by intro; norm_num)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hr.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) (sqrt_nonneg r))
    hs (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hN.le,mul_rpow (by positivity) hA.le,← rpow_mul hr.le,
    eta,rpow_add hr,show dual p = 1/2 + delta p by unfold dual delta; ring,rpow_add hA,
    ← sqrt_eq_rpow,← sqrt_eq_rpow]
  ring

theorem derivative_gain (hp : 2 < p) (hr : 0 < r) (hE : 0 < E) (hd : 0 < d)
    (hi : d ≤ E) (hu : d ≤ (r^order ν)⁻¹) :
    √(E*d/r) ≤ r^(-beta ν p)*E^dual p := by
  have hh : 0 < p := by linarith
  have h : √d ≤ E^delta p * ((r^order ν)⁻¹)^(1/p) := by
    rw [sqrt_eq_rpow,show (1/2:ℝ) = delta p+1/p by unfold delta; ring,rpow_add hd]
    exact mul_le_mul (rpow_le_rpow hd.le hi (delta_pos hp).le)
      (rpow_le_rpow hd.le hu (one_div_pos.mpr hh).le) (by positivity) (by positivity)
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul hE.le]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)) (sqrt_nonneg _)).trans_eq ?_
  rw [Real.inv_rpow (by positivity),← rpow_mul hr.le,beta,neg_add, rpow_add hr,
    rpow_neg hr.le,rpow_neg hr.le,show order ν/p = order ν*(1/p) by ring,
    show dual p = 1/2+delta p by unfold dual delta; ring,rpow_add hE,← sqrt_eq_rpow,← sqrt_eq_rpow]
  ring

end Gain


end
end LSV.Calibration.CIR
