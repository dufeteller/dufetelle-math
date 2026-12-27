/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityMixture

/-!
# Weighted identities for the first two moments of a biased conditional probability
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}


open ProbabilityTheory
variable {Y : Measure α} [IsProbabilityMeasure Y] {κ σ : Kernel α ℝ}
  [IsMarkovKernel κ] [IsMarkovKernel σ] {m : α → ℝ}


theorem tilt_snd [SFinite K] [SFinite S] :
    tilt (S.prod K) Prod.snd = S.prod (tilt K id) := by
  unfold tilt
  rw [prod_withDensity_right measurable_id.ennreal_ofReal]
  rfl

theorem Covariance.rectangle (hv : Covariance Y κ σ) (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z))
    (hi : Integrable id (Y.bind κ)) {E F : Set ℝ} (he : MeasurableSet E) (hf : MeasurableSet F) :
    (∫⁻ z, σ z E * (ENNReal.ofReal (m z) * σ z F) ∂Y) =
      (Y.bind σ) E * (∫⁻ z, ENNReal.ofReal (m z) * σ z F ∂Y) := by
  have : IsFiniteMeasure (tilt (Y.bind κ) id) := by
    rw [(hv.coupled h).size_bias hi]
    exact ⟨by rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.ofReal_lt_top⟩
  have ha := congrArg (fun μ : Measure (ℝ × ℝ) => tilt μ Prod.snd (E ×ˢ F))
    (hv.independent h hi)
  rw [tilt_mixture _ _ measurable_snd (he.prod hf),tilt_snd,Measure.prod_prod,
    tilt_mixture _ _ measurable_id hf] at ha
  refine Eq.trans (lintegral_congr_ae ?_) (ha.trans (congrArg (_ * ·) (lintegral_congr_ae ?_)))
  · filter_upwards [h] with z hz
    have : IsFiniteMeasure (tilt (κ z) id) := by
      rw [hz.law]
      exact ⟨by rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.ofReal_lt_top⟩
    rw [Kernel.prod_apply,tilt_snd,Measure.prod_prod,hz.law,Measure.smul_apply,smul_eq_mul]
  · filter_upwards [h] with z hz
    rw [hz.law,Measure.smul_apply,smul_eq_mul]

theorem Covariance.first_moment (hv : Covariance Y κ σ)
    (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) (hi : Integrable id (Y.bind κ))
    (hm : Measurable m) {E : Set ℝ} (he : MeasurableSet E) :
    (∫⁻ z, σ z E ∂tilt Y m) = (Y.bind σ) E * tilt Y m univ := by
  have hh := hv.rectangle h hi he MeasurableSet.univ
  simp only [measure_univ,mul_one] at hh
  rw [tilt,lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (σ.measurable_coe he),
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [Pi.mul_apply,mul_comm] using hh

theorem Covariance.second_moment (hv : Covariance Y κ σ)
    (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) (hi : Integrable id (Y.bind κ))
    (hm : Measurable m) {E : Set ℝ} (he : MeasurableSet E) :
    (∫⁻ z, σ z E * σ z E ∂tilt Y m) = (Y.bind σ) E * (∫⁻ z, σ z E ∂tilt Y m) := by
  have hh := hv.rectangle h hi he he
  erw [tilt,lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal
    ((σ.measurable_coe he).mul (σ.measurable_coe he)),
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (σ.measurable_coe he)]
  simp only [Pi.mul_apply]
  refine Eq.trans (lintegral_congr fun z => ?_) hh
  ac_rfl


end Rigidity

end
end LSV.Calibration.CIR
