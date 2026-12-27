/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerLaw

/-!
# Absolute conditional entropy relative to the CIR power weight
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


def relative (ν : ℝ) (u : ℝ → ℝ) (y : ℝ) := y^(1-ν)*u y
def entropy (ν : ℝ) (u : ℝ → ℝ) (y : ℝ) := u y * |log (relative ν u y)|

theorem relative_eq (ν δ d : ℝ) (hy : 0 < y) : relative ν (law ν δ d) y =
    exp (-y)/Gamma ν * ratio ν δ d y * exp (-d) := by
  rw [relative,law,gamma,← mul_assoc,← mul_assoc,← mul_div_assoc,← mul_assoc,
    ← rpow_add hy,show 1-ν+(ν-1)=0 by ring,rpow_zero,one_mul]

include hd hν
theorem log_bound (h : |d| ≤ size ν δ) (hy : 0 < y) :
    |log (relative ν (law ν δ d) y)| ≤ y + (2+|log (Gamma ν)|) := by
  obtain ⟨hl,hu⟩ := ratio_range hν hd h hy
  have hr : 0 < ratio ν δ d y := by linarith
  have h₁ := log_le_sub_one_of_pos hr
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hr)
  have he : (ratio ν δ d y)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hr]; linarith
  rw [log_inv] at h₂
  have ha := abs_le.mp (h.trans (size_le hν hd))
  have hb := abs_le.mp (le_refl |log (Gamma ν)|)
  have := Gamma_pos_of_pos hν.1
  rw [relative_eq _ _ _ hy,log_mul (by positivity) (by positivity),
    log_mul (by positivity) hr.ne',log_div (by positivity) this.ne',log_exp,log_exp,abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem entropy_bound (h : |d| ≤ size ν δ) :
    Integrable (entropy ν (law ν δ d)) ray ∧
    (∫ y, entropy ν (law ν δ d) y ∂ray) ≤ 2*ν+(2+|log (Gamma ν)|) := by
  obtain ⟨hi,hi'⟩ := normalized hν hd d
  obtain ⟨hj,hj'⟩ := barycentre hν hd d
  let c := 2+|log (Gamma ν)|
  have hh : ∀ᵐ y ∂ray, ‖entropy ν (law ν δ d) y‖ ≤ law ν δ d y*y+law ν δ d y*c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := (law_range hν hd h hy).1
    rw [entropy,Real.norm_of_nonneg (mul_nonneg hu.le (abs_nonneg _)),← mul_add]
    exact mul_le_mul_of_nonneg_left (log_bound hν hd h hy) hu.le
  have hf : Integrable (fun y => law ν δ d y*y+law ν δ d y*c) ray := hj.add (hi.mul_const _)
  refine ⟨hf.mono' (by apply Measurable.aestronglyMeasurable; unfold entropy relative law gamma ratio tilt mode shrink; fun_prop) hh,?_⟩
  have he := norm_integral_le_of_norm_le hf hh
  rw [integral_add hj (hi.mul_const _),hj',integral_mul_const,hi',one_mul,Real.norm_eq_abs] at he
  refine ((le_abs_self _).trans he).trans (add_le_add ?_ le_rfl)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_range
    (by rw [abs_neg]; exact h.trans (size_le hν hd) : |-d| ≤ 1/8)).2 hν.1.le

end Layer

end
end LSV.Calibration.CIR
