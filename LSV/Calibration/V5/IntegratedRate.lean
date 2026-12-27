/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Supply
import LSV.Calibration.V5.RateMeasurability

/-!
# Integration of the weighted dissipation estimate in price

The threshold on L precedes the choice of date, tests, parameters
and rank. Only a section of the scalar score is needed at this step.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def Potential.lift (f : ℝ × ℝ → ℝ) (w : Point) := f (w.1,w.2.2)

theorem Potential.growth (P : Potential d) :
    Growth P (lift P.R) ∧ Growth P (lift P.U) := by
  have hm : Measurable (fun w : Point => (w.1,w.2.2)) := by fun_prop
  refine ⟨⟨P.mR.comp hm,1,one_pos,fun w hw => ?_⟩,
    ⟨P.mU.comp hm,1,one_pos,fun w hw => ?_⟩⟩
  · rw [lift,Real.norm_of_nonneg (zero_le_one.trans (P.R_one hw)),one_mul]
  rw [lift,Real.norm_of_nonneg (zero_le_one.trans (P.lower _ hw.1 _ hw.2)),one_mul]
  exact P.upper _ hw.1 _ hw.2

private theorem integral_budget {ν : Measure ℝ} {a b c : ℝ} {f r d u s : ℝ → ℝ}
    (hc : 0 < c) (hf : Integrable f ν) (hr : Integrable r ν) (hu : Integrable u ν)
    (hs : Integrable s ν) (hd : Measurable d) (hp : ∀ x, 0 ≤ d x)
    (h : ∀ᵐ x ∂ν, f x + r x + c*d x ≤ a*u x + b*s x) :
    Integrable d ν ∧
    (∫ x, f x ∂ν) + (∫ x, r x ∂ν) + c*(∫ x, d x ∂ν) ≤
      a*(∫ x, u x ∂ν) + b*(∫ x, s x ∂ν) := by
  have hi := (hu.const_mul a).fun_add (hs.const_mul b)
  have hj := hf.fun_add hr
  have hk : Integrable d ν := by
    refine ((hi.sub hj).div_const c).mono' hd.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (hp x),le_div_iff₀ hc,Pi.sub_apply]
    linarith
  refine ⟨hk,?_⟩
  have hh := integral_mono_ae (hj.fun_add (hk.const_mul c)) hi h
  rwa [integral_add hj (hk.const_mul _),integral_add hf hr,integral_const_mul,
    integral_add (hu.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul] at hh

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests) (v : ι → ℝ)

def budget (Q : ProbabilityMeasure ℝ) (f : ℝ × ℝ → ℝ) :=
  ∫ x, A.mean (Potential.lift f) (A.input v x) ∂(Q : Measure ℝ)

def totalDissipation (Q : ProbabilityMeasure ℝ) :=
  ∫ x, A.dissipationMean φ (A.input v x) ∂(Q : Measure ℝ)

def totalRate (Q : ProbabilityMeasure ℝ) :=
  ∫ x, A.supply φ v x ∂(Q : Measure ℝ)

end Stage

theorem Bounds.integrated_dissipation (B : Bounds P D) (H : Target d)
    {Q : ℝ → ProbabilityMeasure ℝ} (q : Interval.PriceDensity d.T Q) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      ∀ {ι : Type} [Fintype ι] (A : Stage P ι) (φ : ι → smoothCompactTests),
        A.t = t → A.test = (fun i => boundedTest (φ i)) → L₀ ≤ A.L →
      ∀ (v : ι → ℝ) (S : ℝ → ℝ),
      SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x) * S x) →
      Integrable (fun x => B.source t (S x)) (Q t : Measure ℝ) →
      Integrable (fun x => A.dissipationMean φ (A.input v x)) (Q t : Measure ℝ) ∧
      A.totalRate φ v (Q t) + A.budget v (Q t) P.R + t^2/8 * A.totalDissipation φ v (Q t) ≤
        A.L * P.C * A.budget v (Q t) P.U +
        H.priceCost * (∫ x, B.source t (S x) ∂(Q t : Measure ℝ)) := by
  obtain ⟨L,hL,h⟩ := B.finite_dissipation H
  refine ⟨max L ((P.rate + 4*P.alpha)*d.T^2),hL.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,B.price_times] with t ht ht'
  intro ι inst A φ hA hφ hl v S hq hs
  subst t
  obtain ⟨hl',hL'⟩ := max_le_iff.mp hl
  have hi := A.supply_integrable φ hφ v hL' (Q A.t) B H
  obtain ⟨hf,he⟩ := A.energy_rate_average φ hφ v hL' q H ht' hq hi
  have hr := (A.regular_mean hL' P.growth.1).integrable ⟨A.t,A.ht⟩ v (Q A.t : Measure ℝ)
  have hu := (A.regular_mean hL' P.growth.2).integrable ⟨A.t,A.ht⟩ v (Q A.t : Measure ℝ)
  have ha : (Q A.t : Measure ℝ) ≪ volume := by
    rw [← q.law A.t A.ht]
    exact withDensity_absolutelyContinuous _ _
  have md : Measurable (fun x => A.dissipationMean φ (A.input v x)) :=
    (A.dissipation_measurable φ).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  unfold Stage.totalRate Stage.budget Stage.totalDissipation
  rw [← he]
  refine integral_budget (div_pos A.scale_pos (by norm_num : (0:ℝ) < 8)) hf hr hu hs md
    (fun x => A.dissipation_nonneg φ (A.input v x)) ?_
  filter_upwards [ha.ae_le ht,ha.ae_le (H.sections (Ioc_subset_Icc_self A.ht)).2] with x hx hx'
  rw [A.mean_law,A.mean_law]
  exact (hx A.ht A φ hφ hl' v _ (S x) hx').2.2

end
end LSV.Calibration.V5
