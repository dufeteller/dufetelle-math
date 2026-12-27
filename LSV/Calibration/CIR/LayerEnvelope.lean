/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerRoots

/-!
# The boundary concentration has exactly bounded integrated cost
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Layer
variable {ν δ y a b p d c : ℝ}

variable (hν : ν ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) (1/2))

variable {K : ℝ}


def cost (ν δ y : ℝ) := (amp ν δ/δ)^2 * (shrink δ y + δ^ν*δ)

include hd
theorem cost_pos (ν y : ℝ) : 0 ≤ cost ν δ y := by
  have := hd.1
  unfold cost shrink
  positivity

theorem cost_mass (hpos : 0 < ν) :
    Integrable (fun y => gamma ν y*y*cost ν δ y) ray ∧
    (∫ y, gamma ν y*y*cost ν δ y ∂ray) = 2*ν := by
  obtain ⟨hi,hi'⟩ := mean hpos
  obtain ⟨hj,hj'⟩ := first hpos hd.1
  have he : (fun y => gamma ν y*y*cost ν δ y) = fun y =>
      (amp ν δ/δ)^2 * (gamma ν y*y*shrink δ y + gamma ν y*y*(δ^ν*δ)) := by
    funext y
    unfold cost
    ring
  rw [he]
  refine ⟨(hj.add (hi.mul_const _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hj (hi.mul_const _),hj',integral_mul_const,hi']
  linear_combination 2*ν * balance hd ν

include hν
theorem horizontal_le (h : |d| ≤ size ν δ) (hk : 0 ≤ K) (ha : |a| ≤ K*size ν δ/δ) :
    |horizontal ν δ d a| ≤ K*(amp ν δ/δ) := by
  have he := (exp_range (h.trans (size_le hν hd))).2
  have hδ := hd.1
  have hs := scale_pos hd ν
  rw [horizontal,abs_div,abs_of_pos hs,abs_mul,abs_of_pos (exp_pos _),div_le_iff₀ hs]
  apply le_trans (mul_le_mul he ha (abs_nonneg _) (by norm_num))
  have hu : 2*size ν δ ≤ amp ν δ*scale ν δ := by linarith [size_pos hd ν,size_scale hd ν]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hu hk]

theorem vertical_le (h : |d| ≤ size ν δ) : |vertical ν δ d| ≤ amp ν δ/δ := by
  have hi := one_le_inv₀ hd.1 |>.mpr (show δ ≤ 1 by linarith [hd.2])
  rw [vertical,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hi),div_eq_mul_inv]
  exact mul_le_mul ((tilt_le hν hd h).trans (by linarith [amp_pos hd ν]))
    (by linarith) (by linarith) (amp_pos hd ν).le

theorem x_cost (h : |d| ≤ size ν δ) (hk : 0 ≤ K) (ha : |a| ≤ K*size ν δ/δ)
    (hy : 0 < y) : (horizontal ν δ d a*mode ν δ y)^2 ≤ K^2 * cost ν δ y := by
  have he : mode ν δ y ^ 2 ≤ shrink δ y + δ^ν*δ := by
    rw [← sq_abs,pow_two]
    apply (mul_le_of_le_one_left (abs_nonneg _) (mode_le hν hd hy)).trans
    have := hd.1
    rw [mode]
    apply (abs_sub _ _).trans
    rw [abs_of_pos (show 0 < shrink δ y from exp_pos _),abs_of_pos (by positivity)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (horizontal_le hν hd h hk ha) 2
  rw [sq_abs,mul_pow] at hh
  rw [mul_pow,cost,← mul_assoc]
  exact mul_le_mul hh he (sq_nonneg _) (by positivity)

theorem y_cost (h : |d| ≤ size ν δ) (hy : 0 < y) :
    (-ratio ν δ d y + vertical ν δ d * shrink δ y)^2 ≤ 8+2*cost ν δ y := by
  have hi := shrink_range ⟨hd.1,show δ ≤ 1 by linarith [hd.2]⟩ hy
  have hh := pow_le_pow_left₀ (abs_nonneg _) (vertical_le hν hd h) 2
  rw [sq_abs] at hh
  have he : shrink δ y ^ 2 ≤ shrink δ y + δ^ν*δ := by
    have := hd.1
    nlinarith [hi.1,hi.2,mul_pos (rpow_pos_of_pos this ν) this]
  have hu : (vertical ν δ d * shrink δ y)^2 ≤ cost ν δ y := by
    rw [mul_pow]
    exact mul_le_mul hh he (sq_nonneg _) (sq_nonneg _)
  have hr := ratio_range hν hd h hy
  nlinarith [hr.1,hr.2,sq_nonneg (ratio ν δ d y + vertical ν δ d * shrink δ y)]

end Layer

end
end LSV.Calibration.CIR
