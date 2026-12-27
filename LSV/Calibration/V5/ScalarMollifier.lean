/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.InteriorGradient
import LSV.Calibration.V5.ScalarKernel
import LSV.ScalarCompactDerivativeBudget
import LSV.ScalarMeasureMollification

/-!
# Scalar laws smoothed by dilations of a fixed compact bump
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


theorem bump_support (hδ : 0 < δ) : tsupport (scalarScaledBump δ) ⊆ Icc (-δ) δ := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (scalarScaledBump_zero δ hδ x h.le))

theorem bump_compact (hδ : 0 < δ) : HasCompactSupport (scalarScaledBump δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (bump_support hδ))

def averageLaw (Q : ℝ → ProbabilityMeasure ℝ) (k : ℝ → ℝ) (a : Field) : Field :=
  fun z => scalarMeasureConvolution (Q z.1) k (fun y => a (z.1,y)) z.2

def density (Q : ℝ → ProbabilityMeasure ℝ) (δ : ℝ) :=
  averageLaw Q (scalarScaledBump δ) (fun _ => 1)

def slope (Q : ℝ → ProbabilityMeasure ℝ) (δ : ℝ) :=
  averageLaw Q (deriv (scalarScaledBump δ)) (fun _ => 1)

variable {k : ℝ → ℝ}

theorem average_bdd (hQ : Continuous Q) (hc : Continuous k) (hk : HasCompactSupport k)
    (ha : Bdd a) : Bdd (averageLaw Q k a) := by
  obtain ⟨B,hB,hb⟩ := ha.bound
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  refine ⟨scalarMeasureConvolution_joint_measurable Q hQ k hc.measurable a ha.meas,
    C*B, mul_nonneg ((norm_nonneg _).trans (hC 0)) hB,fun z => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun y => show ‖k (z.2-y)*a (z.1,y)‖ ≤ C*B by
      rw [norm_mul,Real.norm_eq_abs (a _)]
      exact mul_le_mul (hC _) (hb _) (abs_nonneg _) ((norm_nonneg _).trans (hC 0))) |>.trans_eq
    (by rw [probReal_univ,mul_one])

theorem average_dx (Q : ℝ → ProbabilityMeasure ℝ) (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (ha : Bdd a) (t x : ℝ) :
    HasDerivAt (fun y => averageLaw Q k a (t,y)) (averageLaw Q (deriv k) a (t,x)) x := by
  obtain ⟨B,_,hb⟩ := ha.bound
  exact scalarMeasureConvolution_hasDerivAt (Q t) k (fun y => a (t,y)) hc hk
    (ha.meas.comp (measurable_const.prodMk measurable_id)) B (fun _ => hb _) x

theorem average_cx (Q : ℝ → ProbabilityMeasure ℝ) (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (ha : Bdd a) (t : ℝ) :
    Continuous (fun x => averageLaw Q k a (t,x)) :=
  continuous_iff_continuousAt.mpr fun x => (average_dx Q hc hk ha t x).continuousAt

theorem plain_continuous (hQ : Continuous Q) (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) :
    Continuous (averageLaw Q k (fun _ => 1)) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hc.continuous
  obtain ⟨C,hC⟩ := hk.deriv.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp hc).2.continuous
  have he (t x : ℝ) : averageLaw Q k (fun _ => 1) (t,x) =
      ∫ y, k (x-y) ∂(Q t : Measure ℝ) := by simp [averageLaw,scalarMeasureConvolution]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun y => k (z.2-y))
    (hc.continuous.comp (continuous_const.sub continuous_id)) M (fun _ => hM _)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((hQ.comp (continuous_fst (Y := ℝ))).continuousAt (x := z)) f
  have hu : Tendsto (fun w : Pt => ∫ y, k (z.2-y) ∂(Q w.1 : Measure ℝ))
      (𝓝 z) (𝓝 (averageLaw Q k (fun _ => 1) z)) := by
    rw [← Prod.mk.eta (p := z),he]
    exact ht
  have hs : Tendsto (fun w : Pt => C * ‖w.2-z.2‖) (𝓝 z) (𝓝 0) := by
    simpa using (((continuous_snd (X := ℝ) (Y := ℝ)).sub (continuous_const (y := z.2))).norm.continuousAt
      (x := z)).tendsto.const_mul C
  refine hu.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) hs)
  rw [Real.dist_eq,← Prod.mk.eta (p := w),he]
  have hi (x : ℝ) : Integrable (fun y => k (x-y)) (Q w.1 : Measure ℝ) :=
    (integrable_const M).mono' (hc.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => hM _)
  rw [← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
  have hb (x y : ℝ) : ‖k x-k y‖ ≤ C*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun a _ => hc.differentiable (by simp) a) (fun _ _ => hC _) (mem_univ x) (mem_univ y)
  apply (norm_integral_le_of_norm_le_const (C := C * ‖w.2-z.2‖) ?_).trans
  · simp
  filter_upwards with y
  first | simpa only [sub_sub_sub_cancel_right] using hb (w.2-y) (z.2-y)
        | simpa only [sub_sub_sub_cancel_right,norm_sub_rev z.2 w.2] using hb (z.2-y) (w.2-y)

end
end LSV.Calibration.V5
