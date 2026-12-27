/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedSmoothing
import LSV.Calibration.CIR.ReferenceFlux

/-!
# Differentiating regularized signed measures in space
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}


theorem signed_dx (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) {s : ℝ}
    (hi : Integrable (fun y => f (s,y)) (Q s : Measure ℝ)) (x : ℝ) :
    HasDerivAt (fun y => averageLaw Q k f (s,y)) (averageLaw Q (deriv k) f (s,x)) x := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  obtain ⟨C,hC⟩ := hk.deriv.exists_bound_of_continuous hd.continuous
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => k (u-y)*f (s,y)) (F' := fun u y => deriv k (u-y)*f (s,y))
    (μ := (Q s : Measure ℝ)) (bound := fun y => C*‖f (s,y)‖) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun u => (convolution_integrable hc.continuous hk hi u).aestronglyMeasurable))
    (convolution_integrable hc.continuous hk hi x)
    (convolution_integrable hd.continuous hk.deriv hi x).aestronglyMeasurable
    (ae_of_all _ (fun y u _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    (hi.norm.const_mul C) ?_).2
  exact ae_of_all _ (fun y u _ => by
    simpa only [Function.comp_def,mul_one,id_eq] using!
      (((hc.differentiable (by simp) (u-y)).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const y)).mul_const (f (s,y))))

theorem smooth_line (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) {s : ℝ}
    (hi : Integrable (fun y => f (s,y)) (Q s : Measure ℝ)) :
    SectionDerivative univ (fun y => averageLaw Q k f (s,y))
      (fun x => averageLaw Q (deriv k) f (s,x)) := by
  have hd := signed_dx (f := f) hc hk hi
  refine SectionDerivative.smooth_line ?_ hd
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt,?_⟩
  rw [show deriv (fun y => averageLaw Q k f (s,y)) = _ from funext fun x => (hd x).deriv]
  exact continuous_iff_continuousAt.mpr fun x =>
    (signed_dx (f := f) (contDiff_infty_iff_deriv.mp hc).2 hk.deriv hi x).continuousAt

theorem clip_time {s : ℝ} (hs : s ≤ T) : times s ≤ times T :=
  Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hs)

theorem clip_plane {s : ℝ} (hs : s ≤ T) : plane s ≤ plane T :=
  Measure.prod_mono (clip_time hs) le_rfl

def short (q : PriceDensity T Q) {s : ℝ} (hs : s ≤ T) : PriceDensity s Q :=
  let h : Ioc 0 s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs
  ⟨q.q,q.measurable,fun t ht => q.law t (h ht),fun t ht => q.integrable t (h ht),
    fun t ht => q.mass t (h ht),fun t ht => q.positive t (h ht),fun t ht => q.continuous t (h ht),
    by obtain ⟨C,hc,hb⟩ := q.bound; exact ⟨C,hc,fun t ht => hb t (h ht)⟩⟩

theorem clip_occupation (hQ : Continuous Q) {s : ℝ} (hs : s ≤ T)
    (hi : Integrable f (occupation T Q hQ)) : Integrable f (occupation s Q hQ) := by
  have hl : occupation s Q hQ ≤ occupation T Q hQ := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [occupation,occupation,Measure.compProd_apply hA,Measure.compProd_apply hA]
    exact lintegral_mono' (clip_time hs) le_rfl
  exact hi.mono_measure hl

end Fisher

end
end LSV.Calibration.CIR
