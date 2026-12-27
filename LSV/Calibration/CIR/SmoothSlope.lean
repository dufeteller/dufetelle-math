/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothLevels

/-!
# Weighted derivative bounds for the mixed flux in (10.5)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}

open Flux (radius radius_pos radius_le radius_limit)


variable (n : ℕ)

theorem θ_smooth (ν : ℝ) (hy : 0 ≤ y) : ContDiffAt ℝ ∞ (θ ν n) y := by
  by_cases hn : n = 0
  · unfold θ
    simp only [hn,ite_true]
    exact contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (by linarith)
  unfold θ
  simp only [hn,ite_false]
  exact (smooth_cut ν _).contDiffAt

theorem θ_initial (ν : ℝ) (hy : 0 ≤ y) : deriv (θ ν 0) y = 1/(1+y)^2 := by
  have hh := (hasDerivAt_id' y).div ((hasDerivAt_id' y).const_add 1) (by linarith : 1+y ≠ 0)
  rw [show deriv (θ ν 0) y = _ from hh.deriv]
  ring

theorem θ_derivative (ν : ℝ) (hn : n ≠ 0) (y : ℝ) :
    deriv (θ ν n) y = deriv (shape ν) (y/radius n) / radius n := by
  have h := (((smooth ν).differentiable (by simp) (y/radius n)).hasDerivAt.comp y
    ((hasDerivAt_id' y).div_const (radius n)))
  unfold θ
  simp only [hn,ite_false]
  exact h.deriv.trans (by ring)

theorem θ_far (ν : ℝ) (hy : y ∉ window n) : deriv (θ ν n) y = 0 := by
  have hn : n ≠ 0 := by intro h; simp [h,window] at hy
  simp only [window,hn,ite_false,mem_Iic,not_le] at hy
  rw [θ_derivative n ν hn,(far_deriv ν ((lt_div_iff₀ (radius_pos n)).mpr hy)).1,zero_div]

theorem θ_bounds (hn : 0 < ν) (hy : 0 < y) :
    |deriv (θ ν n) y| ≤ C ν/radius n ∧
    |y*deriv (θ ν n) y| ≤ 2*C ν ∧
    |y*deriv (θ ν n) y| ≤ 3*C ν*θ ν n y := by
  have hr := radius_pos n
  have hc := one_le ν
  have ht := (level_bounds hn n hy).1.1
  by_cases h : n = 0
  · subst n
    have hh : 0 < 1+y := by linarith
    have hu : y/(1+y)^2 ≤ y/(1+y) :=
      div_le_div_of_nonneg_left hy.le hh (by nlinarith)
    have hv : y/(1+y) ≤ 1 := (div_le_one hh).mpr (by linarith)
    rw [θ_initial ν hy.le,show radius 0 = 1 by simp [radius],div_one,
      abs_of_pos (by positivity : 0 < 1/(1+y)^2),← mul_div_assoc,mul_one,abs_of_pos (by positivity)]
    exact ⟨(div_le_self zero_le_one (by nlinarith)).trans hc,by linarith,
      hu.trans (le_mul_of_one_le_left (by positivity) (by linarith))⟩
  have hd : |deriv (θ ν n) y| ≤ C ν/radius n := by
    rw [θ_derivative n ν h,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (bounds hn (div_pos hy hr).le).2.1 hr.le
  refine ⟨hd,?_⟩
  by_cases hf : y ∈ window n
  · simp only [window,h,ite_false,mem_Iic] at hf
    have hq := (div_le_iff₀ hr).mpr hf
    have hu := lower hn (div_pos hy hr).le hq
    have hm : y/radius n ≤ 3*θ ν n y := by simp only [θ,h,ite_false,cut];linarith
    have he : |y*deriv (θ ν n) y| ≤ C ν * (y/radius n) := by
      rw [abs_mul,abs_of_pos hy]
      exact (mul_le_mul_of_nonneg_left hd hy.le).trans_eq (by ring)
    exact ⟨he.trans ((mul_le_mul_of_nonneg_left hq (pos _).le).trans_eq (mul_comm ..)),
      he.trans ((mul_le_mul_of_nonneg_left hm (pos _).le).trans_eq (by ring))⟩
  rw [θ_far n ν hf,mul_zero,abs_zero]
  have := pos ν
  exact ⟨by positivity,by positivity⟩

end SmoothCut
end
end LSV.Calibration.CIR
