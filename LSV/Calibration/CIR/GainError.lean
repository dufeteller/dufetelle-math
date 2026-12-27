/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainScales

/-!
# Compensated logarithms with a separate floor and small conditional mass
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


theorem floor_error (hr : 0 < r) (ha : 1 ≤ a) (hm : 0 < M) (hl : 0 ≤ L)
    (hu : 1-L ≤ u) (hd : |1-L| ≤ d) (hi : r*u ≤ d^2*M) :
    |log (L+r^a*M)| ≤ (2+2*(a+1)*|log r|)*d + log (1+r^a*M) := by
  have hd' := (abs_nonneg _).trans hd
  have h₀ : 0 < r^a*M := by positivity
  have h₁ := add_pos_of_nonneg_of_pos hl h₀
  have h₂ := log_nonneg (show 1 ≤ 1+r^a*M by linarith)
  have he := abs_le.mp hd
  have hc : 0 ≤ 2*(a+1)*|log r| *d := by have := one_pos.trans_le ha; positivity
  rw [abs_le]
  constructor
  · rcases le_total (1/2:ℝ) L with h|h
    · have h₃ := log_le_sub_one_of_pos (inv_pos.mpr h₁)
      rw [log_inv] at h₃
      have h₄ : (L+r^a*M)⁻¹ ≤ 1+2*d := by
        rw [inv_le_iff_one_le_mul₀ h₁]
        nlinarith only [he.2,mul_le_mul_of_nonneg_left h hd',h₀,mul_nonneg hd' h₀.le]
      linarith
    have h₃ : 1/2 ≤ d := by linarith [he.2]
    have h₄ : 0 < d := by linarith
    have h₅ : (L+r^a*M)⁻¹ ≤ (2*d)^2/r^(a+1) := by
      rw [inv_le_iff_one_le_mul₀ h₁,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
        one_mul,rpow_add_one hr.ne']
      have huu : 1/2 ≤ u := by linarith
      have hh : r ≤ 4*d^2*M := by nlinarith [mul_le_mul_of_nonneg_left huu hr.le]
      nlinarith only [mul_le_mul_of_nonneg_left hh (rpow_nonneg hr.le a),mul_nonneg (sq_nonneg d) hl]
    have h₆ := log_le_log (inv_pos.mpr h₁) h₅
    rw [log_inv,log_div (by positivity) (by positivity),log_pow,log_rpow hr] at h₆
    norm_num at h₆
    have h₇ := mul_le_mul_of_nonneg_left (neg_le_abs (log r)) (show 0 ≤ a+1 by linarith)
    have h₈ := mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ (a+1)*|log r| by have := one_pos.trans_le ha; positivity)
    have h₉ := log_le_sub_one_of_pos h₄
    have h₁₀ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [log_mul (by norm_num) h₄.ne'] at h₆
    linarith
  have hb : L+r^a*M ≤ (1+d)*(1+r^a*M) := by nlinarith [he.1]
  have ht := log_le_log h₁ hb
  rw [log_mul (by positivity) (by positivity)] at ht
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+d)]

theorem log_growth (hv : 0 ≤ v) (ha : a ∈ Icc (1/2:ℝ) 1) :
    log (1+v) ≤ 2*v^a := by
  rcases le_total v 1 with h|h
  · have hh : v ≤ v^a := by
      simpa using rpow_le_rpow_of_exponent_ge_of_imp hv h ha.2 (by intro; norm_num)
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+v)]
  have he : 1+v ≤ (1+√v)^2 := by nlinarith [sqrt_nonneg v,sq_sqrt hv]
  have ht := log_le_log (by positivity) he
  rw [log_pow] at ht
  norm_num at ht
  have hh : √v ≤ v^a := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le h ha.1
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+√v)]

end Gain


end
end LSV.Calibration.CIR
