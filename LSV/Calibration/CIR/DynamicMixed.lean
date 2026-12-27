/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTurn

/-!
# Conditional derivative term of the mixed covariance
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)


def cross (w : Cylinder) := w.2 * deriv (θ P.ν n) w.2 * U.h.conditional w
def mix (z : ℝ × ℝ) := ∫ y, U.cross n (z,y) ∂ray

theorem cross_meas : Measurable (U.cross n) :=
  (measurable_snd.mul ((measurable_deriv _).comp measurable_snd)).mul U.h.conditional_measurable

theorem mix_meas : Measurable (U.mix n) :=
  (U.cross_meas n).stronglyMeasurable.integral_prod_right'.measurable

theorem layer_int (hz : U.h.Fibre z) :
    Integrable (fun y => θ P.ν n y * U.h.conditional (z,y)) ray := by
  refine (hz.density.const_mul (C P.ν)).mono'
    ((SmoothCut.meas _ _).mul (U.h.conditional_measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  obtain ⟨hl,hu⟩ := (SmoothCut.level_bounds P.positive n hy).1
  rw [Real.norm_of_nonneg (mul_nonneg hl (hz.nonnegative y))]
  exact mul_le_mul_of_nonneg_right hu (hz.nonnegative y)

theorem cross_bounds (hz : U.h.Fibre z) :
    Integrable (fun y => U.cross n (z,y)) ray ∧
    |U.mix n z| ≤ 2*C P.ν*U.nearZero n z ∧ |U.mix n z| ≤ 3*C P.ν*U.layer n z := by
  have hh : ∀ᵐ y ∂ray, ‖U.cross n (z,y)‖ ≤
      2*C P.ν * (window n).indicator (fun v => U.h.conditional (z,v)) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [cross,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hz.nonnegative y)]
    by_cases h : y ∈ window n
    · rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (SmoothCut.θ_bounds n P.positive hy).2.1 (hz.nonnegative _)
    rw [indicator_of_notMem h,SmoothCut.θ_far n _ h,mul_zero,abs_zero,zero_mul,mul_zero]
  have hi := (hz.density.indicator (SmoothCut.window_meas n)).const_mul (2*C P.ν)
  have hc := hi.mono' ((U.cross_meas n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable hh
  refine ⟨hc,?_,?_⟩
  · rw [nearZero,← integral_const_mul]
    exact norm_integral_le_of_norm_le hi hh
  rw [← Real.norm_eq_abs,mix,layer,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((U.layer_int n hz).const_mul (3*C P.ν)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [cross,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hz.nonnegative y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (SmoothCut.θ_bounds n P.positive hy).2.2 (hz.nonnegative _)

theorem inverse_mean (hz : U.Values z) : (√(U.M z))⁻¹ ≤ √(U.I z)/P.ν := by
  have hp := P.positive
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  obtain ⟨Q,hq,he,_⟩ := hz.profile
  have ht := Q.inverse_mean_bound
  rw [hq,he] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,div_pow,sq_sqrt hm.le,sq_sqrt hi,← one_div,div_le_div_iff₀ hm (by positivity),
    one_mul,mul_comm (U.I z)]
  exact ht

end Quadratic.Construction
end
end LSV.Calibration.CIR
