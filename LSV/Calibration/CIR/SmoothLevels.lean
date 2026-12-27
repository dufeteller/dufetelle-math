/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothError
import LSV.Calibration.CIR.FluxScale

/-!
# Dyadic smooth masses including the exceptional first scale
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


def θ (ν : ℝ) (n : ℕ) (y : ℝ) :=
  if n = 0 then y/(1+y) else cut ν (radius n) y

def window (n : ℕ) : Set ℝ := if n = 0 then univ else Iic (2*radius n)

theorem window_meas (n : ℕ) : MeasurableSet (window n) := by
  unfold window
  split
  · exact MeasurableSet.univ
  exact measurableSet_Iic

theorem next (n : ℕ) : radius (n+1) = radius n/2 := by rw [radius,radius,pow_succ]; ring

theorem window_sub (n : ℕ) : window (n+1) ⊆ window n := by
  simp only [window,Nat.succ_ne_zero,ite_false,next]
  split
  · exact subset_univ _
  exact Iic_subset_Iic.mpr (by linarith [radius_pos n])

theorem outside (ν : ℝ) (n : ℕ) (hy : y ∉ window n) : θ ν n y = 1 := by
  by_cases hn : n = 0
  · simp [window,hn] at hy
  simp only [window,hn,ite_false,mem_Iic,not_le] at hy
  simp only [θ,hn,ite_false,cut,far ν ((lt_div_iff₀ (radius_pos n)).mpr hy)]

theorem limit (ν : ℝ) (hy : 0 < y) : Tendsto (fun n => θ ν n y) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0,radius_limit.eventually (gt_mem_nhds (half_pos hy))]
    with n hn hr
  exact (outside ν n (by simp [window,hn.ne',show 2*radius n < y by linarith])).symm

theorem meas (ν : ℝ) (n : ℕ) : Measurable (θ ν n) := by
  unfold θ
  by_cases hn : n = 0
  · simp only [hn,ite_true]; fun_prop
  simp only [hn,ite_false]
  exact (smooth_cut ν _).continuous.measurable

theorem level_bounds (hn : 0 < ν) (n : ℕ) (hy : 0 < y) :
    θ ν n y ∈ Icc 0 (C ν) ∧ θ ν n y ≤ (C ν/radius n)*y ∧
      y/(radius n+y) ≤ 3*θ ν n y ∧ θ ν n y ≤ 3*C ν*(y/(radius n+y)) := by
  by_cases h : n = 0
  · have hc := one_le ν
    have hh := div_pos hy (by linarith : 0 < 1+y)
    simp only [θ,h,ite_true,radius,pow_zero,div_one]
    exact ⟨⟨hh.le,((div_le_one (by linarith)).2 (by linarith)).trans hc⟩,
      (div_le_self hy.le (by linarith)).trans (le_mul_of_one_le_left hy.le hc),
      by linarith,le_mul_of_one_le_left hh.le (by linarith)⟩
  simp only [θ,h,ite_false]
  exact cut_bounds hn (radius_pos n) hy

theorem comparable (hn : 0 < ν) (n : ℕ) (hy : 0 < y) :
    θ ν (n+1) y ≤ 18*C ν*θ ν n y ∧ θ ν n y ≤ 18*C ν*θ ν (n+1) y := by
  have ha := (level_bounds hn n hy).2.2
  have hb := (level_bounds hn (n+1) hy).2.2
  have hr := radius_pos n
  have hc := pos ν
  have hi : y/(radius n+y) ≤ y/(radius (n+1)+y) :=
    div_le_div_of_nonneg_left hy.le (by have := radius_pos (n+1); positivity) (by rw [next]; linarith)
  have hj : y/(radius (n+1)+y) ≤ 2*(y/(radius n+y)) := by
    rw [next,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  constructor
  · refine hb.2.trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left ha.1
      (by norm_num : (0:ℝ) ≤ 2))) hc.le]
  refine ha.2.trans ?_
  have hk := (hi.trans hb.1).trans (show 3*θ ν (n+1) y ≤ 6*θ ν (n+1) y by
    linarith [(level_bounds hn (n+1) hy).1.1])
  linarith only [mul_le_mul_of_nonneg_left hk hc.le]

theorem reference (hn : 0 < ν) (n : ℕ) (hy : 0 < y) :
    θ ν 0 y ≤ 3*θ ν n y ∧ θ ν n y ≤ 3*C ν/radius n*θ ν 0 y := by
  have hh := (level_bounds hn n hy).2.2
  have hr := radius_pos n
  have hu := radius_le n
  change y/(1+y) ≤ _ ∧ _ ≤ _ * (y/(1+y))
  refine ⟨(div_le_div_of_nonneg_left hy.le (by positivity) (by linarith)).trans hh.1,hh.2.trans ?_⟩
  rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc,div_div]
  have hc := pos ν
  gcongr
  nlinarith

end SmoothCut
end
end LSV.Calibration.CIR
