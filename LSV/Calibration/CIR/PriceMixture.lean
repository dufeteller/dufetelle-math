/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RegularFamily

/-!
# Uniform Gaussian control for all continuous price representatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (SectionDerivative)
namespace Regularization
variable {a : Field} {T r x y t : ℝ} (H : V5.Elliptic a T)

open V5 (start Transitions PriceEquation)
open LSV.Interval (PriceDensity)
variable {c C δ R : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q)


include H in
theorem mixture (hQ : PriceEquation a T Q) (ht : t ∈ Ioc 0 T) (y : ℝ) :
    q.q (t,y) = ∫ x, start a x (t,y) ∂(Q 0 : Measure ℝ) := by
  obtain ⟨hm,hc,_,_,_,_,B,V,_,_,hB,hV,hk,_⟩ := H.kernel (ht.1.le.trans ht.2)
  obtain ⟨_,_,hh⟩ := LSV.Interval.kernel_mixture_regular _ hV hB hk
    (fun s hs => hc 0 s le_rfl hs.1 hs.2) (Q 0)
  have he := (H.score_density hQ).signedParametrixMixture H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip
  let f (z : ℝ) := scalarParametrixInitialMixture a (Q 0) (t,z)
  have hf : Continuous f := (hh t ht).1
  have hp := ((H.kernel (ht.1.le.trans ht.2)).initialMixture H.measurable Q he).2.1 t ht
  have hu := (withDensity_eq_iff_of_sigmaFinite
    (q.continuous _ ht).measurable.ennreal_ofReal.aemeasurable
    hf.measurable.ennreal_ofReal.aemeasurable).mp ((q.law t ht).trans (he t ht).2.2.2.symm)
  have ha : (fun z => q.q (t,z)) =ᵐ[volume] f := by
    filter_upwards [hu] with z hz
    have hh' : 0 < f z := hp z
    simpa only [ENNReal.toReal_ofReal (q.positive t ht z).le,ENNReal.toReal_ofReal hh'.le] using
      congrArg ENNReal.toReal hz
  exact congrFun (Measure.eq_of_ae_eq ha (q.continuous _ ht) hf) y

theorem point_bounds (h : Transitions a T c C) (ht : t ∈ Ioc 0 T) (x y : ℝ) :
    c/√t*exp (-C*(x-y)^2/t) ≤ start a x (t,y) ∧ start a x (t,y) ≤ C/√t := by
  have hh := h.bound 0 t x y le_rfl ht.1 ht.2
  rw [sub_zero] at hh
  exact ⟨hh.1,hh.2.trans (mul_le_of_le_one_right (div_nonneg h.hC.le (sqrt_nonneg _))
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.hc.le) (sq_nonneg _)) ht.1.le)))⟩

theorem mixture_int (h : Transitions a T c C) (ha : Measurable a)
    (ht : t ∈ Ioc 0 T) (ν : ProbabilityMeasure ℝ) (y : ℝ) :
    Integrable (fun x => start a x (t,y)) (ν : Measure ℝ) := by
  refine (integrable_const (C/√t)).mono'
    ((V5.start_measurable ha).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hh := point_bounds h ht x y
  rw [Real.norm_of_nonneg ((mul_nonneg (div_nonneg h.hc.le (sqrt_nonneg _))
    (exp_pos _).le).trans hh.1)]
  exact hh.2

include H in
theorem upper (hQ : PriceEquation a T Q) (h : Transitions a T c C)
    (ht : t ∈ Ioc 0 T) (y : ℝ) : q.q (t,y) ≤ C/√t := by
  rw [mixture H q hQ ht]
  apply (integral_mono (mixture_int h H.measurable ht (Q 0) y)
    (integrable_const _) (fun x => (point_bounds h ht x y).2)).trans_eq
  simp

end Regularization

end
end LSV.Calibration.CIR
