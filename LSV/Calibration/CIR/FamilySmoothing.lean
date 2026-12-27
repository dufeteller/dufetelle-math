/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyGap

/-!
# Uniform approximation by convolution on the full horizon
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

open Sequence.Limit.WeakSolution (secondBudget)
variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))

open Quadratic.Construction (Admissible incrementScale incrementScale_pos ballConstant variationCap uniform_toll)
variable (hm : P.ν ≤ m) (hm₁ : 1 ≤ (m:ℝ)) (hN : F.Bounded)


open V5 (penalty)

def smoothed (k n : ℕ) := spatialMollification k ((D.model P).extended (F.density n))

theorem smoothed_integrable (k n : ℕ) :
    Integrable (F.smoothed k n) (D.model P).ambient :=
  spatialMollification_integrable (D.model P).clock k _
    ((D.model P).extended_measurable (F.U n).h.measurable)
    ((D.model P).extended_integrable (F.U n).h.density.1)

theorem smoothed_nonneg (k n : ℕ) (z : LSV.Interval.Point) : 0 ≤ F.smoothed k n z :=
  lsvMollify_nonneg k _ (ae_of_all _ fun _ =>
    (D.model P).extended_nonnegative (F.U n).h.nonnegative _) z.2

def kernelError (k n : ℕ) (w : (ℝ × ℝ) × ℝ) :=
  lsvKernel k w.1 * F.gap n (-w.1) w.2

theorem kernelError_integrable (k n : ℕ) :
    Integrable (F.kernelError k n) (volume.prod (D.model P).clock) := by
  have hm : Measurable (F.kernelError k n) :=
    ((lsvKernel_smooth k).continuous.measurable.comp measurable_fst).mul
      (((F.U n).gap_measurable).comp (measurable_fst.neg.prodMk measurable_snd))
  have hi := ((lsvKernel_integrable k).mul_prod
    (integrable_const (μ := (D.model P).clock) (2:ℝ)))
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (F.U n).good_times] with z hz
  have hb := (F.U n).gap_bounds (-z.1) hz
  have hk := lsvKernel_nonneg k z.1
  exact (Real.norm_of_nonneg (mul_nonneg hk hb.1)).trans_le
    (mul_le_mul_of_nonneg_left hb.2 hk)

include hi hm hm₁ hN in
theorem smoothing_bound : ∀ ε > (0:ℝ), ∃ k : ℕ, ∀ n : ℕ,
    (∫ z, |F.smoothed k n z - (D.model P).extended (F.density n) z| ∂(D.model P).ambient) ≤ ε := by
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (F.gap_small hi hm hm₁ hN hε)
  obtain ⟨k,hk⟩ := (V5.penalty_tends.eventually (gt_mem_nhds hr)).exists
  refine ⟨k,fun n => ?_⟩
  have hp := (D.model P).extended_integrable ((F.U n).h.density.1)
  have hm := F.smoothed_integrable k n
  have hi := F.kernelError_integrable k n
  have hj := (hm.sub hp).abs
  refine (integral_prod _ hj).trans_le ?_
  refine (integral_mono_ae hj.integral_prod_left hi.integral_prod_right ?_).trans ?_
  · filter_upwards [(F.U n).good_times] with t ht
    exact smoothing_gap _ ht.plane k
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


end Family

end Regularization

end
end LSV.Calibration.CIR
