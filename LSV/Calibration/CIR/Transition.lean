/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Endpoints
import LSV.Heston.CIR.MomentIntegrability
import LSV.Heston.CIR.LaplaceEvolution

/-!
# CIR Laplace transform for a general initial law on the closed half-line
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation

def laplace (η : Measure ℝ) (s : ℝ) := ∫ y, exp (-(y*s)) ∂η

/-- At time t, c = σ²(1-exp(-κt))/(2κ), d = exp(-κt).
This is the affine transform, integrated against an arbitrary initial law. -/
structure Transition (ν c d : ℝ) (μ η : Measure ℝ) : Prop where
  shape : 0 < ν
  scale : 0 < c
  decay : 0 < d
  start : ∀ᵐ y ∂μ, 0 ≤ y
  nonnegative : ∀ᵐ y ∂η, 0 ≤ y
  transform : ∀ s > 0, laplace η s = ∫ y, laplaceKernel c (y*d) ν s ∂μ

namespace Transition
variable {ν c d s : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)

theorem integrable_exp (hη : ∀ᵐ y ∂η, 0 ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => exp (-(y*s))) η := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hη] with y hy
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (by nlinarith)

omit [IsProbabilityMeasure η] in
include H in
theorem kernel_integrable (hs : 0 < s) : Integrable (fun y => laplaceKernel c (y*d) ν s) μ := by
  have hc := H.scale
  have hd := H.decay
  refine (integrable_const ((1+c*s)^(-ν))).mono' (by unfold laplaceKernel; fun_prop) ?_
  filter_upwards [H.start] with y hy
  unfold laplaceKernel
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

omit [IsProbabilityMeasure η] in
include H in
theorem lower_constant : 0 < laplace μ (d/c) := by
  have hi := integrable_exp H.start (div_pos H.decay H.scale).le
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) hi).mpr
  rw [show Function.support (fun y => exp (-(y*(d/c)))) = univ by
    ext x; simp [Function.mem_support],measure_univ]
  exact one_pos

omit [IsProbabilityMeasure η] in
include H in
theorem bounds (hs : 0 < s) :
    (1+c*s)^(-ν) * laplace μ (d/c) ≤ laplace η s ∧ laplace η s ≤ (1+c*s)^(-ν) := by
  have hc := H.scale
  have hd := H.decay
  have hi := H.kernel_integrable hs
  rw [H.transform _ hs]
  constructor
  · unfold laplace
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_exp H.start (div_pos hd hc).le).const_mul _) hi ?_
    filter_upwards [H.start] with y hy
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg hy hd.le]
  · have hh := integral_mono_ae hi (integrable_const ((1+c*s)^(-ν)) (μ := μ)) (by
      filter_upwards [H.start] with y hy
      exact mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    simpa using hh

include H in
theorem positive : ∀ᵐ y ∂η, 0 < y := by
  have hc := H.scale
  have ht : Tendsto (fun s : ℝ => 1+c*s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hc |>.congr
      (fun x => mul_comm x c))
  have hl : Tendsto (fun s : ℝ => (1+c*s)^(-ν)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop H.shape).comp ht
  have hz : (∫ y, ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) y ∂η) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop 0] with s hs
    refine le_trans (integral_mono_ae ((integrable_const _).indicator (measurableSet_singleton _))
      (integrable_exp H.nonnegative hs.le) ?_) (H.bounds hs).2
    exact ae_of_all _ fun y => by
      by_cases hy : y = 0
      · simp [hy]
      simp [hy,(exp_pos _).le]
  rw [integral_indicator (measurableSet_singleton _),setIntegral_const,smul_eq_mul,mul_one] at hz
  have he : η {0} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm hz measureReal_nonneg)
  have hn : ∀ᵐ y ∂η, y ≠ 0 := by
    rw [ae_iff]
    simpa using he
  filter_upwards [H.nonnegative,hn] with y hy h
  exact lt_of_le_of_ne hy (Ne.symm h)

end Transition

end
end LSV.Calibration.CIR
