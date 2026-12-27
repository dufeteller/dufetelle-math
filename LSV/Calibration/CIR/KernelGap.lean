/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GlobalGap
import LSV.Calibration.CIR.SmoothingGap

/-!
# Uniform approximation by convolution on the full horizon
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


def kernelError (k n : ℕ) (w : (ℝ × ℝ) × ℝ) :=
  lsvKernel k w.1 * F.gap n (-w.1) w.2

theorem kernelError_integrable (k n : ℕ) :
    Integrable (F.kernelError k n) (volume.prod (D.model P).clock) := by
  have hm : Measurable (F.kernelError k n) :=
    ((lsvKernel_smooth k).continuous.measurable.comp measurable_fst).mul
      ((F.gap_measurable n).comp (measurable_fst.neg.prodMk measurable_snd))
  have hi := ((lsvKernel_integrable k).mul_prod
    (integrable_const (μ := (D.model P).clock) (2:ℝ)))
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (D.model P).ae_clock] with z hz
  have hb := F.gap_bounds n (-z.1) ⟨z.2,hz⟩
  have hk := lsvKernel_nonneg k z.1
  exact (Real.norm_of_nonneg (mul_nonneg hk hb.1)).trans_le
    (mul_le_mul_of_nonneg_left hb.2 hk)

theorem smoothing_bound : F.SmoothingBound := by
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (F.gap_small hε)
  obtain ⟨k,hk⟩ := (V5.penalty_tends.eventually (gt_mem_nhds hr)).exists
  refine ⟨k,fun n => ?_⟩
  have hp := (D.model P).extended_integrable (F.integrable_density n)
  have hm := spatialMollification_integrable (D.model P).clock k _
    ((D.model P).extended_measurable (F.measurable n)) hp
  have hi := F.kernelError_integrable k n
  have hj := (hm.sub hp).abs
  refine (integral_prod _ hj).trans_le ?_
  refine (integral_mono_ae hj.integral_prod_left hi.integral_prod_right ?_).trans ?_
  · filter_upwards [(D.model P).ae_clock] with t ht
    exact smoothing_gap _ (F.planeDensity_integrable n ⟨t,ht⟩) k
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left ((lsvKernel_integrable k).mul_const ε)
    (fun y => ?_)).trans_eq ?_
  · dsimp only [kernelError]
    rw [integral_const_mul]
    by_cases hz : lsvKernel k y = 0
    · simp [hz]
    have hy : y ∈ Function.support ((lsvMollifierBump k).normed volume) := hz
    rw [(lsvMollifierBump k).support_normed_eq] at hy
    have hu : ‖y‖ < penalty k := by
      simpa only [Metric.mem_ball,dist_zero_right,lsvMollifierBump,penalty] using hy
    have hv : -y ∈ Metric.ball (0 : ℝ × ℝ) r := by
      simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hu.trans hk
    exact mul_le_mul_of_nonneg_left (h _ hv n).le (lsvKernel_nonneg _ _)
  rw [integral_mul_const,lsvKernel_mass,one_mul]

end Sequence

end
end LSV.Calibration.CIR
