/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingStatic

/-!
# Differentiating a backward transform along the V5 solution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open LSV.Interval.Clock
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {U : V5.Potential (data F)}
  {E : V5.Directions (data F)} {B : V5.Bounds U E} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}

theorem static_derivative (hr : 0 < r) (ht : t ∈ Ioo 0 (data F).T) :
    HasDerivAt (expected F S.law (value r)) (expected F S.law (reaction (params F) r) t) t := by
  have hc := expected_continuous S (f := reaction (params F) r) (by
    unfold reaction value Parameters.drift; fun_prop) (fun _ => (params F).reaction_bound hr)
  have he := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (he.const_add (expected F S.law (value r) 0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [static S hr (Ioo_subset_Icc_self hu),intervalIntegral.integral_of_le hu.1.le]

def backwardMean (F : V5.CIRLoading.Inputs) (L : ProbabilityMeasure (Paths (data F).T))
    (t r s : ℝ) :=
  ∫ z, (params F).phi t r s (Y F s z) ∂(L : Measure (Paths (data F).T))

theorem backward_diagonal (hr : 0 < r) (ht : t ≤ (data F).T)
    (hs : s ∈ Ioo 0 t) : HasDerivAt (backwardMean F S.law t r) 0 s := by
  let f := fun u v z => (params F).phi t r u (Y F v z)
  let g := fun u v z => (params F).speed t r u (Y F v z)
  refine Diagonal.diagonal (f := f) (g := g) (ν := (S.law : Measure (Paths (data F).T)))
    (B := (params F).speedBound r) hs ?_ ?_ ?_ ?_
  · intro u hu v _
    have hm : Measurable ((params F).phi t r u) := by unfold Parameters.phi cirPhi; fun_prop
    exact (integrable_const (1:ℝ)).mono' (hm.comp (Y_meas F v)).aestronglyMeasurable
      ((Y_nonneg S).mono fun z hz => (params F).phi_bound hr hu.2.le (hz v))
  · filter_upwards [(Y_nonneg S)] with z hz v _ u hu
    exact ⟨((params F).backward t hr).time u (Ioo_subset_Icc_self hu) _ (hz v),
      (params F).speed_bound hr hu.2.le (hz v)⟩
  · refine ae_of_all _ fun z => ?_
    have hc : ContinuousAt (fun w : ℝ × ℝ => (w.1,Y F w.2 z)) (s,s) :=
      continuousAt_fst.prodMk ((Y_continuous z).continuousAt.comp continuousAt_snd)
    have hh : ContinuousAt (Function.uncurry ((params F).speed t r) ∘
        (fun w : ℝ × ℝ => (w.1,Y F w.2 z))) (s,s) :=
      ((params F).speed_continuous hr (z := (s,Y F s z)) hs.2.le).comp
        (f := fun w : ℝ × ℝ => (w.1,Y F w.2 z)) hc
    exact hh
  have hd := static_derivative S ((params F).slope_bounds hr hs.2.le).1
    (show s ∈ Ioo 0 (data F).T from ⟨hs.1,hs.2.trans_le ht⟩)
  have he : (∫ z, g s s z ∂(S.law : Measure (Paths (data F).T))) =
      -((params F).prefactor t r s * expected F S.law (reaction (params F) ((params F).slope t r s)) s) := by
    rw [expected,← integral_const_mul,← integral_neg]
    exact integral_congr_ae ((Y_nonneg S).mono fun z hz => (params F).speed_eq _ _ _ (hz s))
  rw [he,neg_neg]
  refine (hd.const_mul ((params F).prefactor t r s)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change (∫ z, f s v z ∂(S.law : Measure (Paths (data F).T))) =
    (params F).prefactor t r s * expected F S.law (value ((params F).slope t r s)) v
  rw [expected,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => (params F).phi_split _ _ _ _)


end Loading


end
end LSV.Calibration.CIR
