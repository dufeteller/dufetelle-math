/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.StripEnergy
import LSV.StrongExistence.ConditionalMomentSections
import Foundations.Analysis.MixedSobolevPrimitiveClosure

/-!
# Identifying the limit of the logarithms and choosing Borel primitives
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

variable {φ : ℕ → PlaneTest d} {L : ℝ} {M δ K : ℝ} {p : Cylinder → ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {Z : ScalarRealization A μ}

theorem SectionDerivative.weak {f g : ℝ → ℝ} (h : SectionDerivative univ f g) :
    HasWeakScalarDerivative f g := by
  obtain ⟨hf,hg,he⟩ := (sectionDerivative_univ_iff _ _).mp h
  exact ⟨hf,hg,fun φ => he φ φ.property.1 φ.property.2⟩

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

theorem lm_limit (B : Bounds P D) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (H : DensityLimit P (fun n => S.density q (σ n)) p) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∀ᵐ t ∂d.clock, ∀ᵐ x ∂volume,
        Tendsto (fun n => S.lm (j n) (t,x)) atTop (𝓝 (log (d.denominator p (t,x)))) := by
  obtain ⟨K,hK,he⟩ := B.variance_growth
  have h := H.multiplier B d.V d.mV hK he
  let V := d.V ∘ point
  obtain ⟨j,hj,hv⟩ := LSV.weighted_marginal_ae_subsequence
    (fun n z => V z * S.density q (σ n) z) (fun z => V z * p z) h.2.1 h.1 h.2.2
  have hh : ∀ᵐ w ∂d.base, ∀ᶠ n in atTop, d.marginal (S.density q (σ n)) w = q.q w := by
    rw [d.base_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.ae_clock] with w hw
    exact hσ.eventually ((S.eventually_calibrated q w.1 hw).mono fun _ h => h.2 w.2)
  have hc : ∀ᵐ w ∂d.base, 0 < d.marginal p w →
      0 < Calibration.conditionalMoment (ν := d.factor) p V (d.marginal p) w :=
    Calibration.conditional_moment_positive_on_support p V _ H.limit_nonnegative
      (d.ae_variance_positive.mono fun _ hz _ => hz) h.1 Filter.EventuallyEq.rfl
  rw [d.base_eq] at hv hc
  have htend := hσ.comp hj.tendsto_atTop
  refine ⟨σ ∘ j,htend,?_⟩
  filter_upwards [H.price_density q.q hh,d.ae_clock,Measure.ae_ae_of_ae_prod hv,
    Measure.ae_ae_of_ae_prod hc] with t he ht hv hc
  filter_upwards [he,hv,hc] with x hex hvx hcx
  have hp := q.positive t ht x
  have hm := hcx (hex.symm ▸ hp)
  have hid : d.denominator p (t,x) = Calibration.conditionalMoment
      (ν := d.factor) p V (d.marginal p) (t,x) := ite_eq_left hm
  rw [hid]
  have hl : Tendsto (fun n => (∫ y, V ((t,x),y) * S.density q (σ (j n)) ((t,x),y) ∂d.factor)
      / q.q (t,x)) atTop (𝓝 (Calibration.conditionalMoment (ν := d.factor)
        p V (d.marginal p) (t,x))) := by
    rw [Calibration.conditionalMoment,hex]
    exact hvx.div_const _
  refine ((Real.continuousAt_log hm.ne').tendsto.comp hl).congr' ?_
  filter_upwards [(S.starts.comp htend).eventually (gt_mem_nhds ht.1)] with n hn
  let k := σ (j n)
  have hw : t ∈ Icc (S.W k).τ d.T := ⟨hn.le,ht.2⟩
  have hu := (S.W k).joint_quotient q (S.θ k) hw x
  rw [Calibration.conditionalMoment,(S.W k).joint_marginal q (S.θ k) hw] at hu
  change log _ = log (d.mean ((S.W k).time t) x ((S.W k).state (S.θ k) (t,x)).law)
  rw [(S.W k).time_eq hw]
  exact congrArg log hu

theorem lm_primitive (B : Bounds P D) (n : ℕ) :
    ∃ F : ℝ × ℝ → ℝ, Measurable F ∧ ∀ t ∈ Icc (S.W n).τ d.T, B.PriceTime t →
      (∀ᵐ x ∂volume, S.lm n (t,x) = F (t,x)) ∧ ∀ a x : ℝ,
      F (t,x) = F (t,a) + ∫ z in a..x, S.ld D n (t,z) := by
  obtain ⟨F,hF,h⟩ := LSV.exists_measurable_weak_moment_representative
    _ _ (S.lm_meas n) (S.ld_meas D n)
  refine ⟨F,hF,fun t ht hb => ?_⟩
  have ht' : B.PriceTime ((S.W n).family t).t := by
    change B.PriceTime ((S.W n).time t)
    rwa [(S.W n).time_eq ht]
  obtain ⟨he,hac,hd⟩ := h t (((S.W n).family t).log_section (planePrefix φ n)
    (S.tests n) (S.θ n t) ht').weak
  refine ⟨he,fun a x => ?_⟩
  have hi : (∫ z in a..x, deriv (fun u => F (t,u)) z) = ∫ z in a..x, S.ld D n (t,z) :=
    intervalIntegral.integral_congr_ae (hd.mono fun _ hz _ => hz)
  rw [← hi,(hac a x).integral_deriv_eq_sub,add_sub_cancel]
end PlaneSequence

end
end LSV.Interval
