/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainPowers

/-!
# Joint pointwise estimates using the first moment and the boundary mass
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


variable {B : ℝ}

structure Bounds (ν r L M B u N A : ℝ) : Prop where
  hr : 0 < r
  small : r ≤ 1
  positive : 0 < M
  lower : 0 ≤ L
  close : 1-L ≤ u
  window : u ∈ Icc (0:ℝ) 1
  energy : 1 ≤ N
  cost : 1 ≤ A
  moment : 2*M ≤ A
  factor : 4*B ≤ N*A
  mass : 2*u ≤ r^ν*A
  control : (1-L)^2 ≤ r*B*u
  inverse : 1 ≤ B*M

namespace Bounds
variable (h : Bounds ν r L M B u N A)
include h

theorem floor :
    (r^order ν+L/M)⁻¹ ≤ N*A := by
  have hr := h.hr
  have hm := h.positive
  have hl := h.lower
  have ha := h.cost
  have hn := h.energy
  have hA : 0 < A := by linarith
  have hN : 0 < N := by linarith
  have he : A ≤ N*A := le_mul_of_one_le_left hA.le hn
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rcases le_total (1/2:ℝ) L with ht|ht
  · have hh : 1 ≤ N*A*(L/M) := by
      rw [← mul_div_assoc,le_div_iff₀ hm]
      nlinarith only [mul_le_mul_of_nonneg_left ht (mul_pos hN hA).le,h.moment,he]
    nlinarith only [hh,mul_nonneg (mul_pos hN hA).le (rpow_nonneg hr.le (order ν))]
  have hh : 1 ≤ N*A*r^order ν := by
    rcases le_total ν 1 with hv|hv
    · rw [order,max_eq_left hv,rpow_one]
      have hb : 0 < B := pos_of_mul_pos_left (one_pos.trans_le h.inverse) hm.le
      nlinarith only [mul_le_of_le_one_right (mul_pos hr hb).le h.window.2,h.control,
        mul_le_mul_of_nonneg_left h.factor hr.le,
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ 1-L by linarith) 2]
    rw [order,max_eq_right hv]
    nlinarith only [mul_le_mul_of_nonneg_right he (rpow_nonneg hr.le ν),h.mass,h.close,ht]
  nlinarith only [hh,mul_nonneg (mul_pos hN hA).le (div_nonneg hl hm.le)]

theorem basic :
    |log (L+r^order ν*M)| ≤ (2+2*(order ν+1)*|log r|)*√(r*B*u) +
      log (1+r^order ν*M) := by
  have hb : 0 < B := pos_of_mul_pos_left (one_pos.trans_le h.inverse) h.positive.le
  have hr := h.hr
  have hu := h.window.1
  refine floor_error hr (le_max_left ..) h.positive h.lower h.close ?_ ?_
  · rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt h.control
  rw [sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h.inverse (mul_nonneg hr.le hu)]

theorem value (hp : 2 < p) :
    |log (L+r^order ν*M)| ≤ (4+2*(order ν+1)*|log r|)*r^eta ν p*√N*A^dual p := by
  have hA := one_pos.trans_le h.cost
  have hN := one_pos.trans_le h.energy
  have hb : 0 < B := pos_of_mul_pos_left (one_pos.trans_le h.inverse) h.positive.le
  have hr := h.hr
  have hm := h.positive
  have ho : 1 ≤ order ν := le_max_left ..
  have h₁ := edge_gain hp hr hA hN hb.le (by linarith [h.factor]) h.window
    (ν := ν) (by linarith [h.mass,h.window.1])
  have h₂ : log (1+r^order ν*M) ≤ 2*r^eta ν p*√N*A^dual p := by
    refine (log_growth (by positivity) (Ico_subset_Icc_self (dual_range hp))).trans ?_
    rw [mul_rpow (by positivity) hm.le,← rpow_mul hr.le,← mul_assoc]
    have ht := rpow_le_rpow_of_exponent_ge hr h.small (eta_le ν hp)
    have hu : 1 ≤ √N := Real.one_le_sqrt.mpr h.energy
    exact mul_le_mul ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hu))
      (rpow_le_rpow hm.le (by linarith [h.moment]) (dual_pos hp).le) (by positivity) (by positivity)
  refine h.basic.trans ?_
  have h₃ : 0 ≤ 2+2*(order ν+1)*|log r| := by have := one_pos.trans_le ho; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ h₃,h₂]

end Bounds

end Gain


end
end LSV.Calibration.CIR
