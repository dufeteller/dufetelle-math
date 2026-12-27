/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothSlope

/-!
# Centered cutoffs as multipliers of the biased law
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

theorem deviation (hn : 0 < ν) (hy : 0 < y) : |θ ν n y - 1| ≤ C ν := by
  obtain ⟨hl,hu⟩ := (level_bounds hn n hy).1
  exact abs_le.mpr ⟨by linarith [one_le ν],by linarith⟩

theorem deviation_square (hn : 0 < ν) (hy : 0 < y) :
    (θ ν n y-1)^2 ≤ 6*C ν^2*radius n*(θ ν n y/y) := by
  have hc := one_le ν
  have ht := (level_bounds hn n hy).1.1
  have hr := radius_pos n
  by_cases h : n = 0
  · subst n
    have hh : 0 < 1+y := by linarith
    have he : θ ν 0 y = y/(1+y) := rfl
    rw [he,show radius 0 = 1 by simp [radius],show y/(1+y)-1 = -1/(1+y) by field_simp;ring]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (C ν)) hy.le]
  by_cases hw : y ∈ window n
  · simp only [window,h,ite_false,mem_Iic] at hw
    have he : 1 ≤ 6*radius n*(θ ν n y/y) := by
      rw [← mul_div_assoc,le_div_iff₀ hy,one_mul]
      have ht' := lower hn (div_pos hy hr).le ((div_le_iff₀ hr).mpr hw)
      have hd : y/radius n ≤ 3*θ ν n y := by simp only [θ,h,ite_false,cut];linarith
      nlinarith only [(div_le_iff₀ hr).mp hd,mul_nonneg hr.le ht]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (deviation n hn hy) 2
    rw [sq_abs] at hs
    exact hs.trans ((le_mul_of_one_le_right (sq_nonneg _) he).trans_eq (by ring))
  rw [outside ν n hw,sub_self]
  norm_num
  positivity

theorem θ_y_square (hn : 0 < ν) (hy : 0 < y) :
    y * deriv (θ ν n) y ^ 2 ≤ 2*C ν^2/radius n := by
  obtain ⟨hl,hu,_⟩ := θ_bounds n hn hy
  calc
    _ = |y*deriv (θ ν n) y| * |deriv (θ ν n) y| := by
      rw [abs_mul,abs_of_pos hy,mul_assoc,← sq,sq_abs]
    _ ≤ 2*C ν * (C ν/radius n) := mul_le_mul hu hl (abs_nonneg _) (by have := pos ν;positivity)
    _ = _ := by ring

end SmoothCut
end
end LSV.Calibration.CIR
