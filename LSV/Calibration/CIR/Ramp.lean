/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Entry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth ramp supported past a prescribed tail cutoff in (4.3)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace Plain
variable {r y : ℝ}

def step (r y : ℝ) := smoothTransition (y/r-1)
def ramp (r y : ℝ) := ∫ z in (0:ℝ)..y, step r z

theorem step_continuous (r : ℝ) : Continuous (step r) :=
  smoothTransition.continuous.comp ((continuous_id.div_const r).sub continuous_const)

theorem step_smooth (r : ℝ) : ContDiff ℝ ∞ (step r) :=
  (smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.div_const r).sub contDiff_const)

theorem step_zero (hr : 0 < r) (hy : y ≤ r) : step r y = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr hy))

theorem step_one (hr : 0 < r) (hy : 2*r ≤ y) : step r y = 1 :=
  smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hr).mpr hy])

theorem ramp_derivative (r y : ℝ) : HasDerivAt (ramp r) (step r y) y :=
  intervalIntegral.integral_hasDerivAt_right ((step_continuous r).intervalIntegrable _ _)
    (step_continuous r).stronglyMeasurable.stronglyMeasurableAtFilter
    (step_continuous r).continuousAt

theorem ramp_continuous (r : ℝ) : Continuous (ramp r) :=
  continuous_iff_continuousAt.mpr fun y => (ramp_derivative r y).continuousAt

theorem ramp_zero (hr : 0 < r) (hy : y ≤ r) : ramp r y = 0 := by
  have he : EqOn (step r) (fun _ => 0) (uIcc 0 y) :=
    fun z hz => step_zero hr (hz.2.trans (max_le hr.le hy))
  rw [ramp,intervalIntegral.integral_congr he]
  simp

theorem ramp_nonneg (r : ℝ) (hy : 0 ≤ y) : 0 ≤ ramp r y :=
  intervalIntegral.integral_nonneg hy fun _ _ => smoothTransition.nonneg _

theorem ramp_upper (r : ℝ) (hy : 0 ≤ y) : ramp r y ≤ y := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) hy
    ((step_continuous r).intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
    (fun _ _ => smoothTransition.le_one _)
  simpa only [ramp,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] using hh

theorem ramp_lower (hr : 0 < r) (hy : 2*r ≤ y) : y-2*r ≤ ramp r y := by
  have he : EqOn (step r) (fun _ => 1) (uIcc (2*r) y) := by
    rw [uIcc_of_le hy]
    exact fun _ hz => step_one hr hz.1
  have hi (a b : ℝ) := (step_continuous r).intervalIntegrable (μ := volume) a b
  rw [ramp,← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2*r)) (hi _ y),
    intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  exact le_add_of_nonneg_left (ramp_nonneg r (by positivity))

theorem step_derivative (r y : ℝ) :
    HasDerivAt (step r) (deriv smoothTransition (y/r-1)/r) y := by
  have hh : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  unfold step
  simpa only [ Function.comp_def,one_div,one_mul,div_eq_mul_inv] using
    (hh (y/r-1)).hasDerivAt.comp y (((hasDerivAt_id' y).div_const r).sub_const 1)

theorem deriv_zero (hr : 0 < r) (hy : y < r ∨ 2*r < y) : deriv (step r) y = 0 := by
  rcases hy with h|h
  · have he : step r =ᶠ[𝓝 y] fun _ => 0 :=
      (gt_mem_nhds h).mono (fun _ hz => step_zero hr (le_of_lt hz))
    exact he.deriv_eq.trans (deriv_const _ _)
  have he : step r =ᶠ[𝓝 y] fun _ => 1 :=
    (lt_mem_nhds h).mono (fun _ hz => step_one hr (le_of_lt hz))
  exact he.deriv_eq.trans (deriv_const _ _)

theorem curvature :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, ∀ y ≥ 0, ‖y*deriv (step r) y‖ ≤ B := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨2*|C|,by positivity,fun r hr y hy => ?_⟩
  by_cases h : y < r ∨ 2*r < y
  · rw [deriv_zero hr h,mul_zero,norm_zero]
    positivity
  push Not at h
  have hi : y/r-1 ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((one_le_div hr).mpr h.1),by linarith [(div_le_iff₀ hr).mpr h.2]⟩
  rw [(step_derivative r y).deriv,← mul_div_assoc,mul_comm, mul_div_assoc,norm_mul,
    Real.norm_of_nonneg (div_nonneg hy hr.le),mul_comm]
  exact mul_le_mul ((div_le_iff₀ hr).mpr h.2) ((hC _ hi).trans (le_abs_self _))
    (norm_nonneg _) two_pos.le

end Plain
end
end LSV.Calibration.CIR
