/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.IntegratedConditionalJensen

/-! Transfer from the primitive inverse-variance moment to the same
conditional moment on a price interval. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV

/-- The probability-normalized conditional inverse moment satisfies the
Jensen bound against the actual local price marginal. In particular the
primitive moment in (15.8) supplies the fibre input of Lemma 15.3. -/
theorem local_conditional_inverse_power_bound
    (J : Set ℝ) (p V : ℝ × ℝ → ℝ) (q : ℝ → ℝ)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV₀ : ∀ z, 0 ≤ V z) (hp₀ : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), 0 ≤ p z)
    (hpi : Integrable p volume) (hMarg : ∀ᵐ x ∂volume.restrict J, (∫ y, p (x,y)) = q x)
    (hq₀ : ∀ᵐ x ∂volume.restrict J, 0 < q x)
    (β : ℝ) (hβ : 1 < β)
    (hβfin : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (p z) * ENNReal.ofReal ((V z)⁻¹)^β ∂volume) ≠ ⊤) :
    let N := Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p (fun z => (V z)⁻¹) q
    (∫⁻ x, ENNReal.ofReal (N x)^β ∂(volume.restrict J).withDensity (ENNReal.ofReal ∘ q)) ≤
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (p z) * ENNReal.ofReal ((V z)⁻¹)^β ∂volume := by
  intro N
  let W := fun z : ℝ × ℝ => (V z)⁻¹
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ)
  let A := fun z : ℝ × ℝ => (W z)^β * p z
  have hWm : Measurable W := hVm.inv
  have hW₀ (z : ℝ × ℝ) : 0 ≤ W z := inv_nonneg.mpr (hV₀ z)
  have hA₀ : ∀ᵐ z ∂volume, 0 ≤ A z :=
    hp₀.mono (fun z hp => mul_nonneg (Real.rpow_nonneg (hW₀ z) _) hp)
  have hConv : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      ENNReal.ofReal (A z) = ENNReal.ofReal (p z) * ENNReal.ofReal (W z)^β := by
    filter_upwards [hp₀] with z hp
    dsimp only [A]
    rw [mul_comm, ENNReal.ofReal_mul hp, ENNReal.ofReal_rpow_of_nonneg (hW₀ z) (zero_le_one.trans hβ.le)]
  have hAm : Measurable A := (hWm.pow_const β).mul hpm
  have hiβ : Integrable A volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable hAm.aestronglyMeasurable hA₀).1
    rwa [lintegral_congr_ae hConv]
  have hiW : Integrable (fun z => W z * p z) volume := by
    have H := integrable_weighted_of_moment p W β hβ hpi hWm.aestronglyMeasurable hp₀
      (by simpa only [abs_of_nonneg (hW₀ _), A] using hiβ)
    exact H
  have hle : μ.prod ν ≤ (volume : Measure (ℝ × ℝ)) := Measure.prod_mono Measure.restrict_le_self le_rfl
  obtain ⟨hN₀, hNi, hNb⟩ := integrated_conditional_power_bound (μ := μ) (ν := ν) p W q β hβ.le
    (hpi.mono_measure hle) (hp₀.filter_mono (ae_mono hle)) hpm hWm hqm hW₀ hq₀ hMarg
    (hiW.mono_measure hle) (hiβ.mono_measure hle)
  have hNn : Measurable N := conditionalMoment_measurable p W q hpm hWm hqm
  change (∫⁻ x, ENNReal.ofReal (N x)^β ∂μ.withDensity (fun x => ENNReal.ofReal (q x))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal
    (hNn.ennreal_ofReal.pow_const β)]
  have he : ∀ᵐ x ∂μ, ENNReal.ofReal (q x) * ENNReal.ofReal (N x)^β =
      ENNReal.ofReal (q x * (N x)^β) := by
    filter_upwards [hq₀,hN₀] with x hq hN
    rw [ENNReal.ofReal_mul hq.le, ENNReal.ofReal_rpow_of_nonneg hN (zero_le_one.trans hβ.le)]
  calc
    _ = ENNReal.ofReal (∫ x, q x * (N x)^β ∂μ) := by
      simp only [Pi.mul_apply]
      rw [lintegral_congr_ae he, ofReal_integral_eq_lintegral_ofReal hNi
        (hq₀.and hN₀ |>.mono (fun _ h => mul_nonneg h.1.le (Real.rpow_nonneg h.2 _)))]
    _ ≤ ENNReal.ofReal (∫ z, A z ∂μ.prod ν) := ENNReal.ofReal_le_ofReal hNb
    _ ≤ _ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hiβ.mono_measure hle) (hA₀.filter_mono (ae_mono hle)),
        ← lintegral_congr_ae hConv]
      exact lintegral_mono' hle le_rfl

end LSV
