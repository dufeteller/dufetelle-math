/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingCoefficient

/-!
# Evolution of spatial averages of the weighted price law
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

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable {b : Field} {s : ℝ}

namespace Transport
variable (A : Transport d)


theorem against_integrable {μ : Measure (ℝ × ℝ)} (hc : Continuous k)
    (hk : HasCompactSupport k) (x : ℝ) (hi : Integrable f μ) : Integrable (against k x f) μ := by
  obtain ⟨C,hb⟩ := hk.exists_bound_of_continuous hc
  exact hi.bdd_mul (hc.measurable.comp (measurable_const.sub measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun _ => hb _)

theorem slice_integral (hQ : Continuous Q) (hc : Continuous k)
    (hk : HasCompactSupport k) (x : ℝ) (hf : Measurable f) (hi : Integrable f (occupation T Q hQ)) :
    Integrable (fun t => averageLaw Q k f (t,x)) (times T) ∧
    (∫ t, averageLaw Q k f (t,x) ∂times T) = ∫ z, against k x f z ∂occupation T Q hQ := by
  have hh := against_integrable hc hk x hi
  refine ⟨?_,(Measure.integral_compProd hh).symm⟩
  have hm := scalarMeasureConvolution_joint_measurable Q hQ k hc.measurable f hf
  have hg := (Measure.integrable_compProd_iff hh.aestronglyMeasurable).mp hh |>.2
  exact hg.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_integral_le_integral_norm _)

include H hQ in
theorem timed (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) :
    Timed d.T (averageLaw Q k A.a) (A.velocity q k) := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hu := A.source_integrable H q hQ
  have hv := A.drift_integrable H q hQ
  refine timed_primitive d.T_pos (fun x =>
    (slice_integral hQ.1 hc.continuous hk x (A.source_meas q) hu).1.fun_add
    (slice_integral hQ.1 hd.continuous hk.deriv x (A.drift_meas q) hv).1) ?_
  intro x t ht
  have hs := clip_occupation hQ.1 ht.2 hu
  have hr := clip_occupation hQ.1 ht.2 hv
  obtain ⟨hi,he⟩ := slice_integral hQ.1 hc.continuous hk x (A.source_meas q) hs
  obtain ⟨hj,hj'⟩ := slice_integral hQ.1 hd.continuous hk.deriv x (A.drift_meas q) hr
  have hl := A.probe hc hk x
  have ha := right_bdd (clip_occupation hQ.1 ht.2 (flux_integrable H q hQ)) hl.space
  have hb : Integrable (against k x A.r) (occupation t Q hQ.1) := hl.time.integrable measurable_id
  rw [← sub_eq_iff_eq_add',intervalIntegral.integral_of_le ht.1]
  erw [integral_add hi hj,he,hj']
  refine (hl.integral H q hQ ht).trans ?_
  erw [← integral_neg,← integral_div,← integral_add (ha.neg.div_const 2) hb,
    ← integral_add (against_integrable hc.continuous hk x hs)
      (against_integrable hd.continuous hk.deriv x hr)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [slope,against,source,drift,Pi.neg_apply]
  ring

end Transport

end Fisher

end
end LSV.Calibration.CIR
