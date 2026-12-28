/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaEnergyCutoffs
import Foundations.Probability.GammaPowerMoments

/-! A compact smooth factor lift normalized under the original gamma law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem gammaMeasure_Ioo_pos {ν rate a b : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (ha : 0 ≤ a) (hab : a < b) :
    0 < gammaMeasure ν rate (Ioo a b) := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Ioo, lintegral_pos_iff_support]
  · have h := measure_mono (μ := volume.restrict (Ioo a b))
      (show Ioo a b ⊆ Function.support (gammaPDF ν rate) from fun y hy =>
        (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos hν hr (ha.trans_lt hy.1))).ne')
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo] at h
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le h
  · exact (measurable_gammaPDFReal ν rate).ennreal_ofReal

/-- An interior smooth factor test with gamma mean one provides a
compactly supported lift for recentering the Galerkin tests. -/
theorem exists_cirCompactMeanLift {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioi 0 ∧
      (∀ y, 0 ≤ η y) ∧ Integrable η (gammaMeasure ν rate) ∧
      (∫ y, η y ∂gammaMeasure ν rate) = 1 := by
  let μ := gammaMeasure ν rate
  let h (y : ℝ) := cirCompactCutoff (1/4) y
  obtain ⟨hSmooth, hCompact, hSupp⟩ := cirCompactCutoff_smooth_support (ε := 1/4) (by norm_num)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν hr
  have hLo (y : ℝ) (ε : ℝ) : 0 ≤ cirLowerCutoff ε y := Real.smoothTransition.nonneg _
  have hHi (y : ℝ) (ε : ℝ) : cirLowerCutoff ε y ≤ 1 := Real.smoothTransition.le_one _
  have hh₀ (y : ℝ) : 0 ≤ h y := mul_nonneg (hLo ..) (sub_nonneg.mpr (hHi ..))
  have hh₁ (y : ℝ) : h y ≤ 1 := by
    unfold h cirCompactCutoff
    exact (mul_le_mul_of_nonneg_right (hHi ..) (sub_nonneg.mpr (hHi ..))).trans
      (by rw [one_mul]; exact sub_le_self _ (hLo ..))
  have hI : Integrable h μ := (integrable_const (1 : ℝ)).mono' hSmooth.continuous.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hh₀ y)]; exact hh₁ y)
  have hz : 0 < ∫ y, h y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hh₀ hI).2
    refine (gammaMeasure_Ioo_pos hν hr (a := 1) (b := 2) (by norm_num) (by norm_num)).trans_le
      (measure_mono (fun y hy => ?_))
    have hy' : y ∈ Ioo (1 : ℝ) 2 := hy
    change h y ≠ 0
    have lo : cirLowerCutoff (1/4) y = 1 := cirLowerCutoff_eq_one (by norm_num) (by linarith [hy'.1])
    have hi : cirLowerCutoff ((1/4 : ℝ)⁻¹) y = 0 := cirLowerCutoff_eq_zero (by norm_num)
      (by norm_num; linarith [hy'.2])
    change cirLowerCutoff (1/4) y*(1-cirLowerCutoff ((1/4 : ℝ)⁻¹) y) ≠ 0
    rw [lo, hi]
    norm_num
  let c := (∫ y, h y ∂μ)⁻¹
  let η y := h y*c
  have hηSmooth : ContDiff ℝ ∞ η := hSmooth.mul contDiff_const
  have hηSupp : tsupport η ⊆ tsupport h := by
    change tsupport (h * (fun _ => c)) ⊆ tsupport h
    exact tsupport_mul_subset_left
  refine ⟨η, hηSmooth, hCompact.mono' (subset_tsupport _ |>.trans hηSupp), hηSupp.trans hSupp,
    (fun y => mul_nonneg (hh₀ y) (inv_nonneg.mpr hz.le)), hI.mul_const c, ?_⟩
  rw [show η = fun y => h y*c from rfl, integral_mul_const]
  exact mul_inv_cancel₀ hz.ne'

/-- Both gamma energy weights and all polynomial moments are finite for
a smooth interior test and its vertical derivative. -/
theorem integrable_cirCompactMeanLift_weighted_energies {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (η : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ η) (hCompact : HasCompactSupport η)
    (heavy : Bool) (n : ℕ) :
    let σ (y : ℝ) := if heavy then 1+y else 1
    Integrable (fun y => σ y*y^n*(η y)^2) (gammaMeasure ν rate) ∧
      Integrable (fun y => σ y*y^n*(deriv η y)^2) (gammaMeasure ν rate) := by
  intro σ
  let μ := gammaMeasure ν rate
  obtain ⟨C, hC, hBound⟩ := hCompact.exists_bound_iteratedFDeriv hSmooth 1
  have hη (y : ℝ) : ‖η y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using hBound 0 zero_le_one y
  have hdη (y : ℝ) : ‖deriv η y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] using hBound 1 le_rfl y
  have iPow (n : ℕ) : Integrable (fun y : ℝ => y^n) μ := by
    simpa only [Real.rpow_natCast] using
      (DufetelleMath.Probability.integrable_gammaMeasure_rpow hν hr (t := (n : ℝ)) (by positivity))
  have iW : Integrable (fun y => σ y*y^n) μ := by
    cases heavy
    · simpa [σ] using iPow n
    · apply ((iPow n).add (iPow (n+1))).congr
      filter_upwards with y
      simp only [Pi.add_apply, σ, ite_true, pow_succ]
      ring
  have energy (f : ℝ → ℝ) (hf : AEStronglyMeasurable f μ) (hb : ∀ y, ‖f y‖ ≤ C) :
      Integrable (fun y => σ y*y^n*(f y)^2) μ := by
    apply iW.mul_bdd (c := C^2) (hf.pow 2)
    exact ae_of_all _ fun y => by
      change ‖(f y)^2‖ ≤ C^2
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb y) _
  exact ⟨energy η hSmooth.continuous.aestronglyMeasurable hη,
    energy (deriv η) ((hSmooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv_one.aestronglyMeasurable) hdη⟩

/-- Both gamma pivot energies of a product lift factor into their price
and factor integrals, with the factor test held fixed. -/
theorem integral_cirCompactMeanLift_product_energy
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (a b : X → ℝ) (η : ℝ → ℝ) (heavy : Bool) :
    let γ := gammaMeasure ν rate
    let σ (y : ℝ) := if heavy then 1+y else 1
    (∫ z : X × ℝ, σ z.2 * (a z.1*η z.2)^2 ∂μ.prod γ) =
      (∫ x, (a x)^2 ∂μ)*(∫ y, σ y*(η y)^2 ∂γ) ∧
    (∫ z : X × ℝ, σ z.2 * (rate*z.2/ν) * (b z.1*η z.2)^2 ∂μ.prod γ) =
      (∫ x, (b x)^2 ∂μ)*(∫ y, σ y*(rate*y/ν)*(η y)^2 ∂γ) ∧
    (∫ z : X × ℝ, σ z.2 * z.2 * (a z.1*deriv η z.2)^2 ∂μ.prod γ) =
      (∫ x, (a x)^2 ∂μ)*(∫ y, σ y*y*(deriv η y)^2 ∂γ) := by
  intro γ σ
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have F (p : X → ℝ) (q g : ℝ → ℝ) :
      (∫ z : X × ℝ, g z.2*(p z.1*q z.2)^2 ∂μ.prod γ) =
      (∫ x, (p x)^2 ∂μ)*(∫ y, g y*(q y)^2 ∂γ) := by
    rw [← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  exact ⟨F a η σ, F b η (fun y => σ y*(rate*y/ν)), F a (deriv η) (fun y => σ y*y)⟩

end DufetelleMath.MathematicalFinance
