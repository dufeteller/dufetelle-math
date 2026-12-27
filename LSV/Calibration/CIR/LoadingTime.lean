/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingMoments

/-!
# Pathwise and expected time integrals of powers of the reciprocal factor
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

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {O : V5.CIRLoading.Orders F}
  {B : V5.Bounds O.potential (V5.CIRLoading.directions F)} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}

variable {p y : ℝ}


def timeline (F : V5.CIRLoading.Inputs) := volume.restrict (Ioc 0 (data F).T)

instance : IsFiniteMeasure (timeline F) := by unfold timeline;infer_instance

instance : NeZero (timeline F) := by
  refine ⟨fun h => ?_⟩
  have he := congrArg (fun m : Measure ℝ => m univ) h
  simp only [timeline,Measure.restrict_apply_univ,volume_Ioc,sub_zero,Measure.coe_zero,
    Pi.zero_apply,ENNReal.ofReal_eq_zero] at he
  exact (data F).T_pos.not_ge he

def rate (F : V5.CIRLoading.Inputs) (p : ℝ) (w : ℝ × Paths (data F).T) := D F w.1 w.2 ^ p

theorem rate_meas (F : V5.CIRLoading.Inputs) (p : ℝ) : Measurable (rate F p) := by
  have hm : Measurable (fun z : ℝ × Paths (data F).T => Y F z.1 z.2) :=
    (V5.Equation.PathLaw.sample_measurable (data F)).snd.snd
  exact (measurable_const.div hm).pow_const _

theorem rate_norm (p : ℝ) : ∀ᵐ z ∂(S.law : Measure (Paths (data F).T)),
    ∀ t : ℝ, ‖rate F p (t,z)‖ = rate F p (t,z) := by
  filter_upwards [Y_nonneg S] with z hz t
  exact Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (hz t)) _)

theorem pathwise (p : ℝ) : ∀ᵐ z ∂(S.law : Measure (Paths (data F).T)),
    Integrable (fun t => rate F p (t,z)) (timeline F) := by
  filter_upwards [S.nonexit] with z hz
  have hy (t : ℝ) : 0 < Y F t z := hz _
  rcases F.right.eq_or_lt with he|hg
  · simp only [rate,D,V5.CIRLoading.reciprocal,← he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_div]
    exact integrable_const _
  have hc : Continuous (fun t => D F t z) :=
    continuous_const.div (Y_continuous z) fun t => (hy t).ne'
  have hu : Continuous (fun t => D F t z ^ p) :=
    hc.rpow_const (fun t => Or.inl (div_pos (sq_pos_of_pos hg) (hy t)).ne')
  exact hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem space_time (hg : 0 < F.g₂) (hp : 0 < p) (hy : 0 < y)
    (hs : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z.2 = y) :
    Integrable (rate F p) ((timeline F).prod (S.law : Measure (Paths (data F).T))) ↔
      p < index F := by
  have ht : ∀ᵐ t ∂timeline F, t ∈ Ioc 0 (data F).T := ae_restrict_mem measurableSet_Ioc
  rw [integrable_prod_iff (rate_meas F p).aestronglyMeasurable]
  constructor
  · intro h
    obtain ⟨t,hu,hi⟩ := (ht.and h.1).exists
    exact (sharp S hg hu hp.le).mp hi
  intro hν
  refine ⟨ht.mono fun t hu => (sharp S hg hu hp.le).mpr hν,?_⟩
  refine (integrable_const ((F.g₂^2)^p*Transition.inverseCeiling (index F) p
    (y*(params F).d F.T))).mono'
      (rate_meas F p).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ht] with t hu
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    integral_congr_ae ((rate_norm S p).mono fun _ hz => hz t)]
  exact uniform S hp hν hy hs hu

end Loading


end
end LSV.Calibration.CIR
