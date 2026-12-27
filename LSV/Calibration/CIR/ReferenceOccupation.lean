/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherUniform
import LSV.Calibration.CIR.EqualMass

/-!
# The scalar density on the time-price plane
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

variable (q : PriceDensity T Q) {t : ℝ}


theorem dates (T : ℝ) : ∀ᵐ z ∂plane T, z.1 ∈ Ioc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t ∂times T, t ∈ Ioc 0 T from
    ae_restrict_mem measurableSet_Ioc)

theorem occupation_eq (hQ : Continuous Q) :
    occupation T Q hQ = (plane T).withDensity (fun z => ENNReal.ofReal (q.q z)) := by
  ext A ha
  have hm := q.measurable.ennreal_ofReal
  rw [occupation,Measure.compProd_apply ha,withDensity_apply _ ha,← lintegral_indicator ha,
    plane,lintegral_prod _ (hm.indicator ha).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ t ∂times T, t ∈ Ioc 0 T from
    ae_restrict_mem measurableSet_Ioc] with t ht
  change (Q t : Measure ℝ) ((fun x => (t,x)) ⁻¹' A) = _
  have hs : MeasurableSet ((fun x : ℝ => (t,x)) ⁻¹' A) := ha.preimage (measurable_const.prodMk measurable_id)
  rw [← q.law t ht,withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : (t,x) ∈ A
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ (fun v => (t,v)) ⁻¹' A from hx)]
  rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ (fun v => (t,v)) ⁻¹' A from hx)]

theorem density_transfer (hQ : Continuous Q) (f : Field) :
    (Integrable f (occupation T Q hQ) ↔ Integrable (fun z => q.q z * f z) (plane T)) ∧
    (∫ z, f z ∂occupation T Q hQ) = ∫ z, q.q z * f z ∂plane T := by
  have hm := q.measurable.aemeasurable (μ := plane T)
  have hn := (dates T).mono fun z hz => (q.positive _ hz z.2).le
  rw [occupation_eq q hQ,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_withDensity_ofReal _ _ hm hn]
  refine ⟨integrable_congr ?_,rfl⟩
  filter_upwards [hn] with z hz
  simp only [smul_eq_mul,ENNReal.toReal_ofReal hz]

end Fisher

end
end LSV.Calibration.CIR
