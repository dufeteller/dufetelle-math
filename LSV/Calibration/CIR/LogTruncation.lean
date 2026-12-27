/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TruncatedMean

/-!
# Value error and inverse denominator bounds for compensated logarithms
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Truncation
variable {ν r y : ℝ}


variable {M E L : ℝ}

theorem log_cost (hr : 0 < r) (hm : 0 < M) (he : 0 < E) (hh : M ≤ E)
    (hi : M⁻¹ ≤ E) (hl : 0 ≤ L) (hx : (L-1)^2 ≤ r*E) :
    |log (L+r*M)| ≤ (2+4*|log r|)*√(r*E) := by
  let d := √(r*E)
  have hd : 0 < d := sqrt_pos_of_pos (mul_pos hr he)
  have hd' : d^2 = r*E := sq_sqrt (mul_pos hr he).le
  have ha : |L-1| ≤ d := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hx
  obtain ⟨hl',hu⟩ := abs_le.mp ha
  have hp := add_pos_of_nonneg_of_pos hl (mul_pos hr hm)
  change |log (L+r*M)| ≤ (2+4*|log r|)*d
  have hpos := mul_nonneg (abs_nonneg (log r)) hd.le
  rw [abs_le]
  constructor
  · rcases le_total (1/2:ℝ) L with h|h
    · have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at h₁
      have h₂ : (L+r*M)⁻¹ ≤ 1 + 2*d := by
        rw [inv_le_iff_one_le_mul₀ hp]
        nlinarith only [hl',mul_le_mul_of_nonneg_left h hd.le,mul_nonneg hr.le hm.le,
          mul_nonneg hd.le (mul_nonneg hr.le hm.le)]
      linarith
    have h₀ : 1/2 ≤ d := by linarith
    have h₁ : (L+r*M)⁻¹ ≤ d^2/r^2 := by
      rw [hd',inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have hh' := (inv_le_iff_one_le_mul₀ hm).mp hi
      nlinarith only [mul_le_mul_of_nonneg_left hh' (sq_nonneg r),
        mul_nonneg (mul_pos hr he).le hl]
    have h₂ := log_le_log (inv_pos.mpr hp) h₁
    rw [log_inv,log_div (by positivity) (by positivity),log_pow,log_pow] at h₂
    norm_num at h₂
    nlinarith only [h₂,log_le_sub_one_of_pos hd,neg_le_abs (log r),
      mul_le_mul_of_nonneg_right h₀ (abs_nonneg (log r))]
  have h₁ : L+r*M ≤ (1+d)^2 := by
    nlinarith only [hu,hd',hd.le,mul_le_mul_of_nonneg_left hh hr.le]
  have h₂ := log_le_log hp h₁
  rw [log_pow] at h₂
  norm_num at h₂
  linarith [log_le_sub_one_of_pos (show 0 < 1+d by positivity)]

theorem denominator (hr : 0 < r) (hm : 0 < M) (hh : M ≤ E)
    (hl : 0 ≤ L) (hx : (L-1)^2 ≤ r*E) :
    M/(L+r*M) ≤ 4*E ∧ M/(L+r*M) ≤ 1/r := by
  have hp := add_pos_of_nonneg_of_pos hl (mul_pos hr hm)
  have he := hm.trans_le hh
  rw [div_le_iff₀ hp,div_le_div_iff₀ hp hr]
  refine ⟨?_,by nlinarith⟩
  rcases le_total (1/2:ℝ) L with h|h
  · nlinarith only [hh,he,mul_le_mul_of_nonneg_left h he.le,
      mul_nonneg he.le (mul_pos hr hm).le]
  have ha : 1/4 ≤ r*E := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right ha hm.le,mul_nonneg he.le hl]

end Truncation

end
end LSV.Calibration.CIR
