/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedEndpoint

/-!
# Time-dependent weak probes of the scalar price law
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


structure Probe (T : ℝ) (f g b : Field) : Prop where
  test : Bdd f
  time : Bdd g
  space : Bdd b
  dt : Timed T f g
  dx : ∀ᵐ t ∂times T, SectionDerivative univ (fun y => f (t,y)) (fun y => b (t,y))
  cont : ∀ t ∈ Icc 0 T, Continuous (fun y => f (t,y))
  support : ∀ t ∈ Icc 0 T, HasCompactSupport (fun y => f (t,y))

theorem right_bdd {μ : Measure (ℝ × ℝ)} (hf : Integrable f μ) (hg : Bdd g) :
    Integrable (fun z => f z*g z) μ := by
  obtain ⟨_,_,hb⟩ := hg.bound
  exact hf.mul_bdd hg.meas.aestronglyMeasurable (ae_of_all _ hb)

include H in
theorem flux_integrable : Integrable (Score.J d q) (occupation d.T Q hQ.1) := by
  have hi := ((integrable_const (1:ℝ)).fun_add (first_moment H q hQ).abs).const_mul
    (Score.constant H)
  refine hi.mono' (Score.measurable q).aestronglyMeasurable ?_
  refine Measure.ae_compProd_of_ae_ae
    (measurableSet_le (Score.measurable q).norm
      (measurable_const.mul (measurable_const.add
        (continuous_abs.measurable.comp q.score_measurable)))) ?_
  filter_upwards [show ∀ᵐ t ∂times d.T, t ∈ Ioc 0 d.T from ae_restrict_mem measurableSet_Ioc]
    with t ht using Score.growth H q ht

theorem Timed.product {p v : Field} (hp : Timed T p v) (hf : Timed T f g)
    (hs : s ∈ Icc 0 T) (x : ℝ) :
    (∫ t, v (t,x)*f (t,x) + p (t,x)*g (t,x) ∂times s) =
      p (s,x)*f (s,x) - p (0,x)*f (0,x) := by
  have ha := ((hp x).1.fun_mul (hf x).1).mono (show uIcc 0 s ⊆ uIcc 0 T by
    rw [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2)
  rw [← show (∫ t, deriv (fun u => p (u,x)*f (u,x)) t ∂times s) = _ from
    (intervalIntegral.integral_of_le hs.1).symm.trans ha.integral_deriv_eq_sub]
  exact integral_congr_ae (ae_mono (clip_time hs.2)
    (((hp x).2.and (hf x).2).mono fun _ ht => (ht.1.fun_mul ht.2).deriv.symm))

theorem base_integrable (Q : ℝ → ProbabilityMeasure ℝ) (hδ : 0 < δ) (s : ℝ) :
    Integrable (fun y => base δ Q (s,y)) :=
  (scalar_integral (Q s : Measure ℝ) (kernel δ) (fun _ => 1)
    (kernel_smooth _).continuous.measurable (kernel_integrable hδ) measurable_const
    (integrable_const _)).1

include H hQ in
theorem Probe.balance (hf : Probe d.T f g b) (hs : s ∈ Icc 0 d.T) (hδ : 0 < δ) :
    (∫ x, base δ Q (s,x)*f (s,x)) - (∫ x, base δ Q (0,x)*f (0,x)) =
      (∫ z, rate H Q δ z*f z ∂plane s) + ∫ z, base δ Q z*g z ∂plane s := by
  have hi := right_bdd ((unit_regular H hQ hδ).velocity.mono_measure (clip_plane hs.2)) hf.test
  have hj := right_bdd (smooth_integrable hQ.1 (unit s) hδ) hf.time
  have hx (r : ℝ) : Integrable (fun x => base δ Q (r,x)*f (r,x)) := by
    obtain ⟨_,_,hh⟩ := hf.test.bound
    exact (base_integrable Q hδ r).mul_bdd
      (hf.test.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => hh _)
  erw [← integral_sub (hx s) (hx 0),← integral_add hi hj,plane,
    integral_prod_symm _ (hi.fun_add hj)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    ((unit_regular H hQ hδ).dt.product hf.dt hs x).symm)

end Fisher

end
end LSV.Calibration.CIR
