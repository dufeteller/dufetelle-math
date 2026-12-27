/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GateTime

/-!
# Endpoint errors bounded by twice the terminal weight
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Flux (radius radius_pos radius_le radius_limit)
namespace Gate
variable {ψ e : Field} {T c d K x t r : ℝ} {m n : ℕ}


def control (T : ℝ) (m : ℕ) (r t : ℝ) := rise m r t - T^m*fall T r t

theorem control_smooth (T : ℝ) (m : ℕ) (r : ℝ) : ContDiff ℝ ∞ (control T m r) :=
  (rise_smooth m r).sub (contDiff_const.mul (fall_smooth T r))

theorem variation_bound (hr : 0 < r) (ht : t ∈ Icc 0 T) (m : ℕ) :
    |deriv (weight T m r) t| ≤ deriv (control T m r) t := by
  obtain ⟨hu,hd⟩ := rise_bounds hr ht m
  have ha := ((rise_smooth m r).differentiable (by simp) t).hasDerivAt
  have hb := ((fall_smooth T r).differentiable (by simp) t).hasDerivAt
  have he : 0 ≤ fall T r t := smoothTransition.nonneg _
  have hf : fall T r t ≤ 1 := smoothTransition.le_one _
  have hg := fall_slope (T := T) (t := t) hr
  unfold weight control
  erw [(ha.mul hb).deriv,(ha.sub (hb.const_mul (T^m))).deriv]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (mul_nonneg hd he),abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.1 hg),
    sub_eq_add_neg]
  exact add_le_add (mul_le_of_le_one_right hd hf)
    (neg_le_neg (mul_le_mul_of_nonpos_right hu.2 hg))

theorem variation (hT : 0 < T) (hr : 0 < r) (m : ℕ) :
    IntegrableOn (fun t => |deriv (weight T m r) t|) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, |deriv (weight T m r) t|) ≤ 2*T^m := by
  have hs : ContDiff ℝ 1 (weight T m r) := (weight_smooth ..).of_le (by simp)
  have hc : ContDiff ℝ 1 (control T m r) := (control_smooth ..).of_le (by simp)
  have hi := hs.continuous_deriv_one.abs.integrableOn_Icc (a := 0) (b := T) (μ := volume)
  have hj := hc.continuous_deriv_one.integrableOn_Icc (a := 0) (b := T) (μ := volume)
  have hh : AbsolutelyContinuousOnInterval (control T m r) 0 T :=
    hc.contDiffOn.absolutelyContinuousOnInterval
  have he := hh.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT.le] at he
  refine ⟨hi.mono_set Ioc_subset_Icc_self,?_⟩
  refine (integral_mono_ae (hi.mono_set Ioc_subset_Icc_self)
    (hj.mono_set Ioc_subset_Icc_self) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact variation_bound hr (Ioc_subset_Icc_self ht) m
  rw [he,control,control]
  have h₁ := (rise_bounds hr (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) m).1.2
  have h₂ := (rise_bounds hr (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩) m).1.1
  have h₃ : 0 ≤ fall T r T := smoothTransition.nonneg _
  have h₄ : fall T r 0 ≤ 1 := smoothTransition.le_one _
  linarith only [h₁,h₂,mul_nonneg (pow_nonneg hT.le m) h₃,
    mul_le_of_le_one_right (pow_nonneg hT.le m) h₄]


end Gate

end
end LSV.Calibration.CIR
