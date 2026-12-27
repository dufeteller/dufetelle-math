/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicWindow

/-!
# Comparing conditional and size-biased lower tails
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable {s t : ℝ}


def biasedNear (z : ℝ × ℝ) :=
  ∫ y, (window n).indicator (fun v => U.root (z,v)^2) y ∂ray

theorem biasedNear_meas : Measurable (U.biasedNear n) :=
  (((U.h.root_measurable .price).pow_const 2).indicator
    (measurable_snd (SmoothCut.window_meas n))).stronglyMeasurable.integral_prod_right'.measurable

theorem biasedNear_bounds (hz : U.h.Fibre z) : U.biasedNear n z ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _)),
    (integral_mono (hz.biased.1.indicator (SmoothCut.window_meas n)) hz.biased.1
      (by intro y; by_cases h : y ∈ window n <;> simp [h,sq_nonneg])).trans_eq hz.biased.2⟩

theorem nearZero_bounds (hz : U.Values z) : U.nearZero n z ∈ Icc 0 1 := by
  obtain ⟨Q,_,_,_,he⟩ := hz.profile
  rw [← he]
  exact SmoothCut.U_bounds Q n

theorem mean_cut (s : ℝ) (hz : U.h.Fibre z) :
    s*(1-U.smallMass s z) ≤ U.M z := by
  have hh := hz.density.indicator (measurableSet_Iio (a := s))
  rw [← hz.mass,smallMass,← integral_sub hz.density hh,← integral_const_mul,M,← hz.average]
  apply integral_mono_ae ((hz.density.sub hh).const_mul _) hz.moment
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  simp only [Pi.sub_apply]
  by_cases h : y < s
  · rw [indicator_of_mem (show y ∈ Iio s from h),sub_self,mul_zero]
    exact mul_nonneg hp.le (hz.nonnegative _)
  rw [indicator_of_notMem (show y ∉ Iio s from h),sub_zero]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (hz.nonnegative _)

theorem biasedNear_mean (hn : n ≠ 0) (hz : U.h.Fibre z) :
    U.M z * U.biasedNear n z ≤ 2*radius n := by
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have hr := radius_pos n
  have ht := hz.biased.1.indicator (SmoothCut.window_meas n)
  rw [biasedNear,← integral_const_mul]
  refine (integral_mono_ae (ht.const_mul (U.M z))
    (hz.density.const_mul (2*radius n)) ?_).trans_eq ?_
  · filter_upwards [hz.horizontal] with y hy
    by_cases h : y ∈ window n
    · rw [indicator_of_mem h,hy]
      simp only [window,hn,ite_false,mem_Iic] at h
      rw [show Physical.mean U.h.p z = U.M z from rfl,mul_div_cancel₀ _ hp.ne']
      exact mul_le_mul_of_nonneg_right h (hz.nonnegative _)
    rw [indicator_of_notMem h,mul_zero]
    exact mul_nonneg (by positivity) (hz.nonnegative _)
  rw [integral_const_mul,hz.mass,mul_one]

theorem nearZero_upper (hn : n ≠ 0) (hz : U.h.Fibre z) :
    U.nearZero n z ≤ U.smallMass (4*√(radius n)) z := by
  have hh : window n ⊆ Iio (4*√(radius n)) := by
    have hr := radius_pos n
    have hp := sqrt_pos_of_pos hr
    have hu := Real.sqrt_le_one.mpr (radius_le n)
    simp only [window,hn,ite_false]
    exact Iic_subset_Iio.mpr (by nlinarith [sq_sqrt hr.le])
  apply integral_mono (hz.density.indicator (SmoothCut.window_meas n))
    (hz.density.indicator measurableSet_Iio)
  intro y
  by_cases h : y ∈ window n
  · rw [indicator_of_mem h,indicator_of_mem (hh h)]
  rw [indicator_of_notMem h]
  exact indicator_nonneg (fun _ _ => hz.nonnegative _) _

theorem biasedNear_upper (hn : n ≠ 0) (hz : U.h.Fibre z) :
    U.biasedNear n z ≤ √(radius n) + U.smallMass (4*√(radius n)) z := by
  have hr := radius_pos n
  have hp := sqrt_pos_of_pos hr
  have hv := U.biasedNear_bounds n hz
  have hw := (U.smallMass_bounds (4*√(radius n)) hz).1
  have hh := (mul_le_mul_of_nonneg_right (U.mean_cut (4*√(radius n)) hz)
    hv.1).trans (U.biasedNear_mean n hn hz)
  have he : (1-U.smallMass (4*√(radius n)) z)*U.biasedNear n z ≤ √(radius n) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*√(radius n))
    rw [← mul_assoc]
    exact hh.trans (by nlinarith [sq_sqrt hr.le])
  nlinarith [mul_le_of_le_one_right hw hv.2]

end Quadratic.Construction
end
end LSV.Calibration.CIR
