/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TestTime
import LSV.Calibration.CIR.MeanSections

/-!
# Distributional time score implies the spatial flux identity on common sections
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (H : V5.Target d)
  (q : PriceDensity d.T Q) {B : ℝ × ℝ → ℝ}

include H in
theorem integrable_J (hQ : V5.PriceEquation d.a d.T Q) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), Integrable (fun x => J d q (s,x)) (Q s : Measure ℝ) := by
  filter_upwards [(moments H q hQ (p := 1) le_rfl).1,
    ae_restrict_mem measurableSet_Ioc] with s h hs
  simp only [rpow_one,abs_mul,abs_of_pos hs.1] at h
  refine (h.div_const s).mono' ((measurable (d := d) q).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,mul_div_cancel_left₀ _ hs.1.ne']

theorem flux_test {s : ℝ} (hs : Good d q s)
    (hi : Integrable (fun x => J d q (s,x)) (Q s : Measure ℝ))
    (φ : scalarCompactTests) :
    2*d.priceAverage Q (delta φ) s =
      -(∫ x, J d q (s,x)*deriv φ.val x ∂(Q s : Measure ℝ)) := by
  have hc := (contDiff_infty_iff_deriv.mp φ.property.1).2
  obtain ⟨K,hK⟩ := φ.property.2.deriv.exists_bound_of_continuous hc.continuous
  obtain ⟨hj,he⟩ := parts q hs.1 hs.2 (hc.of_le (by simp)) φ.property.2.deriv
  have hl := hi.mul_bdd hc.continuous.aestronglyMeasurable (ae_of_all _ hK)
  rw [V5.Data.priceAverage,← integral_const_mul]
  have hh (x : ℝ) : 2*(d.a (s,x)/2 * delta φ x) =
      change (deriv φ.val) (d.a (s,x)) (J d q (s,x)) x - J d q (s,x)*deriv φ.val x := by
    unfold delta change
    ring
  simp_rw [hh]
  rw [integral_sub hj hl,he,zero_sub]

include H in
theorem TimeScore.flux_derivative (hQ : V5.PriceEquation d.a d.T Q) (h : TimeScore d.T Q B) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), SectionDerivative univ
      (fun x => q.q (s,x)*J d q (s,x)) (fun x => q.q (s,x)*(2*B (s,x))) := by
  let f (z : ℝ × ℝ) := q.q z*J d q z
  let D (z : ℝ × ℝ) := q.q z*(2*B z)
  have hi := integrable_J H q hQ
  have hg := good H q hQ
  have hf : ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), Integrable (fun x => f (s,x)) := by
    filter_upwards [hi,hg] with s hs h'
    exact (density_integral q h'.1 hs).1
  have hd : ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), Integrable (fun x => D (s,x)) := by
    filter_upwards [h.first,hg] with s hs h'
    exact (density_integral q h'.1 (hs.const_mul 2)).1
  simp_rw [Interval.sectionDerivative_iff_weak]
  refine FluxEstimates.scalar_test_common_ae_whole _ f D hf hd (fun φ => ?_)
  filter_upwards [hi,hg,h.first,h.pair_eq H hQ φ] with s hs h' hb he
  obtain ⟨K,hK⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hc := (contDiff_infty_iff_deriv.mp φ.property.1).2
  obtain ⟨R,hR⟩ := φ.property.2.deriv.exists_bound_of_continuous hc.continuous
  have h₁ := (density_integral q h'.1
    ((hb.const_mul 2).mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hK))).2
  have h₂ := (density_integral q h'.1
    (hs.mul_bdd hc.continuous.aestronglyMeasurable (ae_of_all _ hR))).2
  simp only [f,D,mul_assoc]
  simp only [mul_assoc,integral_const_mul] at h₁ h₂
  unfold pair at he
  rw [h₁,h₂,he,flux_test q h' hs]

end Score

end
end LSV.Calibration.CIR
