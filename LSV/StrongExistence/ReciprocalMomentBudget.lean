/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.PositiveMoments
import LSV.Centering
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Weighted Hölder estimate for the reciprocal conditional moment (Lemma 15.3). -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LSV

/-- The centred part of the reciprocal-moment derivative is bounded by the
geometric mean of the centred energy and the inverse conditional moment.
Apply Hölder with the scalar marginal as the measure `q`. -/
theorem reciprocal_moment_centered_budget {E : Type*} [MeasurableSpace E]
    (q : Measure E) (D N G : E → ℝ≥0∞) (β : ℝ) (hβ : 1 < β)
    (hD : AEMeasurable D q) (hN : AEMeasurable N q)
    (hG : ∀ᵐ x ∂q, G x ≤ (D x ^ (1 / 2 : ℝ)) * (N x ^ (1 / 2 : ℝ))) :
    let s := 2 * β / (1 + β)
    (∫⁻ x, G x ^ s ∂q) ^ (2 / s) ≤
      (∫⁻ x, D x ∂q) * (∫⁻ x, N x ^ β ∂q) ^ (1 / β) := by
  let s : ℝ := 2 * β / (1 + β)
  change (∫⁻ x, G x ^ s ∂q) ^ (2 / s) ≤ _
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hden : 0 < 1 + β := by positivity
  have hs : 0 < s := div_pos (by positivity) hden
  have hs2 : s < 2 := by
    change 2 * β / (1 + β) < 2
    exact (div_lt_iff₀ hden).2 (by linarith)
  have hsβ : 1 / s = 1 / 2 + 1 / (2 * β) := by
    dsimp [s]
    field_simp
    <;> ring
  have hnorm := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hs hs2 hsβ q
    (hD.pow_const (1 / 2 : ℝ)) (hN.pow_const (1 / 2 : ℝ))
  have hp : (∫⁻ x, G x ^ s ∂q) ≤
      ∫⁻ x, (D x ^ (1 / 2 : ℝ) * N x ^ (1 / 2 : ℝ)) ^ s ∂q :=
    lintegral_mono_ae (hG.mono fun _ h => ENNReal.rpow_le_rpow h hs.le)
  have hp' := (ENNReal.rpow_le_rpow hp (one_div_nonneg.mpr hs.le)).trans hnorm
  have hsq := ENNReal.rpow_le_rpow hp' (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hleft : 1 / s * 2 = 2 / s := by ring
  have hright : 1 / (2 * β) * 2 = 1 / β := by ring
  have hβpow : (1 / 2 : ℝ) * (2 * β) = β := by ring
  simpa only [← ENNReal.rpow_mul, hleft, hright, hβpow, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one] using hsq

/-- The centred dissipation estimate for the actual normalized weight `V/M`
gives the square estimate used in the weighted Hölder step. -/
theorem reciprocal_moment_centered_fibre {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (V f : E → ℝ)
    (hV : ∀ᵐ y ∂ν, 0 < V y) (hiV : Integrable V ν)
    (hiInv : Integrable (fun y => (V y)⁻¹) ν)
    (hf : Integrable f ν) (hf0 : (∫ y, f y ∂ν) = 0)
    (hiVf : Integrable (fun y => V y * f y) ν) :
    let M := ∫ y, V y ∂ν
    let w := fun y => V y / M
    let m := ∫ y, w y * f y ∂ν
    let D := fun y => w y * (f y - m)^2
    Integrable D ν →
      (m / Real.sqrt M)^2 ≤ (∫ y, (V y)⁻¹ ∂ν) * (∫ y, D y ∂ν) := by
  dsimp only
  let M := ∫ y, V y ∂ν
  let w := fun y => V y / M
  let m := ∫ y, w y * f y ∂ν
  let D := fun y => w y * (f y - m)^2
  intro hD
  change Integrable D ν at hD
  change (m / Real.sqrt M)^2 ≤ _ * (∫ y, D y ∂ν)
  have hM : 0 < M := probability_positive_mean V hiV hV
  have hwpos : ∀ᵐ y ∂ν, 0 < w y := hV.mono fun _ hy => div_pos hy hM
  have hw : Integrable w ν := hiV.div_const M
  have hiw : Integrable (fun y => (w y)⁻¹) ν := by
    simpa [w, div_eq_mul_inv, mul_inv_rev] using hiInv.const_mul M
  have hwf : Integrable (fun y => w y * f y) ν := by
    simpa only [w, div_eq_mul_inv, mul_right_comm] using hiVf.div_const M
  have hwone : (∫ y, w y ∂ν) = 1 := by
    rw [show (∫ y, w y ∂ν) = M / M from integral_div M V]
    exact div_self hM.ne'
  have h := centered_dissipation w f hwpos hw hiw hf hwf hwone hf0 hD
  have hinv : (∫ y, (w y)⁻¹ ∂ν) = M * ∫ y, (V y)⁻¹ ∂ν := by
    simp only [w, div_eq_mul_inv, mul_inv_rev, inv_inv, integral_const_mul]
  rw [hinv] at h
  have hD0 : 0 ≤ ∫ y, D y ∂ν := integral_nonneg_of_ae
    (hwpos.mono fun y hy => mul_nonneg hy.le (sq_nonneg (f y - m)))
  rw [div_pow, Real.sq_sqrt hM.le]
  apply (div_le_iff₀ hM).2
  change m^2 ≤ _ at h
  nlinarith only [h, hD0]

/-- The price-dependent logarithmic derivative is controlled by the weighted
square from (15.9), with the original conditional mean in the denominator. -/
theorem reciprocal_moment_log_derivative_fibre {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (V l : E → ℝ)
    (hV : ∀ᵐ y ∂ν, 0 < V y) (hiV : Integrable V ν)
    (hil : Integrable (fun y => V y * l y) ν)
    (hisq : Integrable (fun y => V y * (l y)^2) ν) :
    let M := ∫ y, V y ∂ν
    let n := (∫ y, V y * l y ∂ν) / M
    (n / Real.sqrt M)^2 ≤ (∫ y, V y * (l y)^2 ∂ν) / M^2 := by
  dsimp only
  let M := ∫ y, V y ∂ν
  let N := ∫ y, V y * l y ∂ν
  let D := ∫ y, V y * (l y)^2 ∂ν
  have hM : 0 < M := probability_positive_mean V hiV hV
  have hh := weighted_cauchy_schwarz V l (fun _ => 1)
    (μ := ν) (hV.mono fun _ hy => hy.le) hisq
    (by simpa only [mul_one] using hil) (by simpa only [one_pow, mul_one] using hiV)
  simp only [one_pow, mul_one] at hh
  change N^2 ≤ D * M at hh
  change (N / M / Real.sqrt M)^2 ≤ D / M^2
  rw [div_pow, Real.sq_sqrt hM.le, div_pow]
  apply (div_le_iff₀ hM).2
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (sq_nonneg M)

/-- The two terms in the derivative of the inverse-root moment give a
single `Lˢ` bound with respect to the scalar marginal restricted to the
price interval. Its mass is at most one. -/
theorem reciprocal_moment_gradient_budget {E : Type*} [MeasurableSpace E]
    (q : Measure E) (hq : q Set.univ ≤ 1) (D N P A B K : E → ℝ≥0∞)
    (β : ℝ) (hβ : 1 < β) (hD : AEMeasurable D q) (hN : AEMeasurable N q)
    (hA : Measurable A) (hB : Measurable B)
    (hcenter : ∀ᵐ x ∂q, A x ≤ D x ^ (1 / 2 : ℝ) * N x ^ (1 / 2 : ℝ))
    (hprice : ∀ᵐ x ∂q, (B x)^2 ≤ P x)
    (hK : ∀ᵐ x ∂q, K x ≤ A x + B x) :
    let s := 2 * β / (1 + β)
    (∫⁻ x, K x ^ s ∂q) ^ (2 / s) ≤ (4 * (2 : ℝ≥0∞) ^ (2 / s)) *
      ((∫⁻ x, D x ∂q) * (∫⁻ x, N x ^ β ∂q) ^ (1 / β) + ∫⁻ x, P x ∂q) := by
  intro s
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hden : 0 < 1 + β := by positivity
  have hs : 0 < s := div_pos (by positivity) hden
  have hs₂ : s < 2 := (div_lt_iff₀ hden).2 (by linarith)
  have hr : 0 ≤ 2 / s := by positivity
  have hsInv : 0 ≤ 1 / s := by positivity
  let r := 2 * s / (2 - s)
  have hr₀ : 0 < r := div_pos (by positivity) (sub_pos.mpr hs₂)
  have he : 1 / s = 1 / 2 + 1 / r := by
    dsimp [r]
    field_simp [hs.ne', (sub_pos.mpr hs₂).ne']
    <;> ring
  have hHold := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hs hs₂ he q hB.aemeasurable
    (aemeasurable_const : AEMeasurable (fun _ : E => (1 : ℝ≥0∞)) q)
  have hBnorm : (∫⁻ x, B x ^ s ∂q) ^ (1 / s) ≤ (∫⁻ x, (B x)^2 ∂q) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (∫⁻ x, (B x)^2 ∂q) ^ (1 / 2 : ℝ) * (q Set.univ) ^ (1 / r) := by
        simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, ENNReal.rpow_two] using hHold
      _ ≤ _ := by
        nth_rw 2 [← mul_one ((∫⁻ x, (B x)^2 ∂q) ^ (1 / 2 : ℝ))]
        gcongr
        simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hq (one_div_nonneg.mpr hr₀.le)
  have hBp : (∫⁻ x, B x ^ s ∂q) ^ (2 / s) ≤ ∫⁻ x, P x ∂q := by
    have h := ENNReal.rpow_le_rpow hBnorm (show (0 : ℝ) ≤ 2 by norm_num)
    have ht : (∫⁻ x, B x ^ s ∂q) ^ (2 / s) ≤ ∫⁻ x, (B x)^2 ∂q := by
      simpa only [← ENNReal.rpow_mul, show 1 / s * 2 = 2 / s by ring,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] using h
    exact ht.trans (lintegral_mono_ae hprice)
  have hAp := reciprocal_moment_centered_budget q D N A β hβ hD hN hcenter
  have hsum : (∫⁻ x, K x ^ s ∂q) ≤ (2 : ℝ≥0∞) ^ s *
      ((∫⁻ x, A x ^ s ∂q) + ∫⁻ x, B x ^ s ∂q) := by
    have hm : Measurable (fun x => A x ^ s + B x ^ s) := (hA.pow_const _).add (hB.pow_const _)
    rw [← lintegral_add_left (hA.pow_const _), ← lintegral_const_mul _ hm]
    apply lintegral_mono_ae
    exact hK.mono (fun x hx => (ENNReal.rpow_le_rpow hx hs.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (A x) (B x) hs.le))
  have he₂ : s * (2 / s) = 2 := by field_simp
  calc
    _ ≤ ((2 : ℝ≥0∞) ^ s * ((∫⁻ x, A x ^ s ∂q) + ∫⁻ x, B x ^ s ∂q)) ^ (2 / s) :=
      ENNReal.rpow_le_rpow hsum hr
    _ = 4 * (((∫⁻ x, A x ^ s ∂q) + ∫⁻ x, B x ^ s ∂q) ^ (2 / s)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul, he₂, ENNReal.rpow_two]
      norm_num
    _ ≤ 4 * ((2 : ℝ≥0∞) ^ (2 / s) * (((∫⁻ x, A x ^ s ∂q) ^ (2 / s)) +
        ((∫⁻ x, B x ^ s ∂q) ^ (2 / s)))) :=
      mul_le_mul_right (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hr) _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_right
        (mul_le_mul_right (add_le_add hAp hBp) ((2 : ℝ≥0∞) ^ (2 / s))) 4

/-- A positive lower bound for the marginal density converts its weighted
spatial norm into the unweighted norm on the same interval. -/
theorem lintegral_rpow_le_weighted_of_density_lower {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (q G : E → ℝ≥0∞) (hq : Measurable q) (hG : Measurable G)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ∞) (hc : ∀ᵐ x ∂μ, c ≤ q x)
    (s r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ x, G x ^ s ∂μ) ^ r ≤ c⁻¹ ^ r * (∫⁻ x, G x ^ s ∂μ.withDensity q) ^ r := by
  have h : c * (∫⁻ x, G x ^ s ∂μ) ≤ ∫⁻ x, G x ^ s ∂μ.withDensity q := by
    rw [← lintegral_const_mul c (hG.pow_const s), lintegral_withDensity_eq_lintegral_mul _ hq (hG.pow_const s)]
    exact lintegral_mono_ae (hc.mono (fun _ hx => mul_le_mul_left hx _))
  have hh := mul_le_mul_right h c⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hcfin, one_mul] at hh
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hr] using ENNReal.rpow_le_rpow hh hr

/-- On a compact cylinder, the scalar density lower bound, the centred
energy, the inverse moment and the price-dependent term in (15.9) give
the mixed gradient bound of (15.10). The conclusion uses the original
measure for space and time. -/
theorem reciprocal_moment_mixed_gradient_budget
    {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] (ν : Measure E) [SFinite ν]
    (μ : Measure X) [SFinite μ] (q D N P A B K : E × X → ℝ≥0∞)
    (hqm : Measurable q) (hDm : Measurable D) (hNm : Measurable N) (hPm : Measurable P)
    (hAm : Measurable A) (hBm : Measurable B) (hKm : Measurable K)
    (β : ℝ) (hβ : 1 < β) (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ∞)
    (hc : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, c ≤ q (t,x))
    (CD CN CP : ℝ≥0∞) :
    let m := fun t => μ.withDensity (fun x => q (t,x))
    (∀ᵐ t ∂ν, m t Set.univ ≤ 1) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂m t, A (t,x) ≤ D (t,x) ^ (1 / 2 : ℝ) * N (t,x) ^ (1 / 2 : ℝ)) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂m t, (B (t,x))^2 ≤ P (t,x)) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂m t, K (t,x) ≤ A (t,x) + B (t,x)) →
    (∫⁻ t, (∫⁻ x, D (t,x) ∂m t) ∂ν) ≤ CD →
    (∀ᵐ t ∂ν, (∫⁻ x, N (t,x)^β ∂m t) ≤ CN) →
    (∫⁻ t, (∫⁻ x, P (t,x) ∂m t) ∂ν) ≤ CP →
    let s := 2 * β / (1 + β)
    (∫⁻ t, (∫⁻ x, K (t,x)^s ∂μ) ^ (2 / s) ∂ν) ≤
      (c⁻¹ ^ (2 / s) * (4 * (2 : ℝ≥0∞) ^ (2 / s))) * (CD * CN ^ (1 / β) + CP) := by
  intro m hmass hcenter hprice hK hD hN hP s
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hs : 0 < s := div_pos (by positivity) (by positivity)
  have hr : 0 ≤ 2 / s := by positivity
  let C := c⁻¹ ^ (2 / s) * (4 * (2 : ℝ≥0∞) ^ (2 / s))
  let Dt := fun t => ∫⁻ x, D (t,x) ∂m t
  let Pt := fun t => ∫⁻ x, P (t,x) ∂m t
  have hm (G : E × X → ℝ≥0∞) (hG : Measurable G) : Measurable (fun t => ∫⁻ x, G (t,x) ∂m t) := by
    have he (t : E) : (∫⁻ x, G (t,x) ∂m t) = ∫⁻ x, q (t,x) * G (t,x) ∂μ := by
      have hmap : Measurable (fun x : X => (t,x)) := measurable_const.prodMk measurable_id
      have hq : Measurable (fun x => q (t,x)) := hqm.comp hmap
      exact lintegral_withDensity_eq_lintegral_mul μ hq (hG.comp hmap)
    simp_rw [he]
    exact (hqm.mul hG).lintegral_prod_right'
  have hDt : Measurable Dt := hm D hDm
  have hPt : Measurable Pt := hm P hPm
  have hDP : Measurable (fun t => Dt t * CN ^ (1 / β) + Pt t) := (hDt.mul measurable_const).add hPt
  have hb : ∀ᵐ t ∂ν, (∫⁻ x, K (t,x)^s ∂μ) ^ (2 / s) ≤ C * (Dt t * CN ^ (1 / β) + Pt t) := by
    filter_upwards [hc, hmass, hcenter, hprice, hK, hN] with t hc hmass hcenter hprice hK hN
    have hmap : Measurable (fun x : X => (t,x)) := measurable_const.prodMk measurable_id
    have h₁ := lintegral_rpow_le_weighted_of_density_lower μ (fun x => q (t,x)) (fun x => K (t,x))
      (hqm.comp hmap) (hKm.comp hmap) c hc₀ hcfin hc s (2 / s) hr
    have h₂ := reciprocal_moment_gradient_budget (m t) hmass (fun x => D (t,x)) (fun x => N (t,x))
      (fun x => P (t,x)) (fun x => A (t,x)) (fun x => B (t,x)) (fun x => K (t,x)) β hβ
      ((hDm.comp hmap).aemeasurable) ((hNm.comp hmap).aemeasurable)
      (hAm.comp hmap) (hBm.comp hmap) hcenter hprice hK
    have hn : (∫⁻ x, N (t,x)^β ∂m t) ^ (1 / β) ≤ CN ^ (1 / β) :=
      ENNReal.rpow_le_rpow hN (one_div_nonneg.mpr hβ₀.le)
    have h₃ : Dt t * (∫⁻ x, N (t,x)^β ∂m t) ^ (1 / β) + Pt t ≤ Dt t * CN ^ (1 / β) + Pt t := by gcongr
    exact h₁.trans (by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_le_mul_right (h₂.trans (mul_le_mul_right h₃ _)) _)
  have hmeasure : (∫⁻ t, Dt t * CN ^ (1 / β) + Pt t ∂ν) ≤ CD * CN ^ (1 / β) + CP := by
    have h₁ : Measurable (fun t => Dt t * CN ^ (1 / β)) := hDt.mul measurable_const
    rw [lintegral_add_left h₁, lintegral_mul_const _ hDt]
    exact add_le_add (mul_le_mul_left hD _) hP
  calc
    _ ≤ ∫⁻ t, C * (Dt t * CN ^ (1 / β) + Pt t) ∂ν := lintegral_mono_ae hb
    _ = C * (∫⁻ t, Dt t * CN ^ (1 / β) + Pt t ∂ν) := lintegral_const_mul _ hDP
    _ ≤ _ := mul_le_mul_right hmeasure _

/-- The square of the inverse-root moment is bounded by the conditional
inverse moment, using the same conditional probability. -/
theorem reciprocal_moment_amplitude_fibre {E : Type*} [MeasurableSpace E]
    (u : Measure E) [IsProbabilityMeasure u] (V : E → ℝ)
    (hV : ∀ᵐ y ∂u, 0 < V y) (hiV : Integrable V u) (hiInv : Integrable (fun y => (V y)⁻¹) u) :
    ((Real.sqrt (∫ y, V y ∂u))⁻¹)^2 ≤ ∫ y, (V y)⁻¹ ∂u := by
  have hM := probability_positive_mean V hiV hV
  rw [inv_pow, Real.sq_sqrt hM.le]
  exact probability_inverse_mean_le V hiV hV hiInv

/-- The inverse moment bound also gives the uniform spatial bound for the
inverse-root moment. This uses the same marginal lower bound as the mixed
gradient estimate. -/
theorem reciprocal_moment_spatial_amplitude_budget {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (q F N : E → ℝ≥0∞) (hq : Measurable q) (hF : Measurable F)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ∞) (hc : ∀ᵐ x ∂μ, c ≤ q x)
    (β : ℝ) (hβ : 1 < β) (C : ℝ≥0∞) :
    let m := μ.withDensity q
    m Set.univ ≤ 1 → (∀ᵐ x ∂m, (F x)^2 ≤ N x) → (∫⁻ x, N x ^ β ∂m) ≤ C →
    let s := 2 * β / (1 + β)
    (∫⁻ x, F x ^ s ∂μ) ≤ c⁻¹ * (1 + C) := by
  intro m hm hFN hC s
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hden : 0 < 1 + β := by positivity
  have hs : 0 < s := div_pos (by positivity) hden
  have hsβ : s ≤ 2 * β := (div_le_iff₀ hden).2 (by nlinarith)
  have hbound : ∀ᵐ x ∂m, F x ^ s ≤ 1 + N x ^ β := by
    filter_upwards [hFN] with x hx
    rcases le_total (F x) 1 with h | h
    · have h' := ENNReal.rpow_le_rpow h hs.le
      rw [ENNReal.one_rpow] at h'
      exact h'.trans (by simp)
    · calc
        _ ≤ F x ^ (2 * β) := ENNReal.rpow_le_rpow_of_exponent_le h hsβ
        _ = ((F x)^2)^β := by rw [ENNReal.rpow_mul, ENNReal.rpow_two]
        _ ≤ N x ^ β := ENNReal.rpow_le_rpow hx hβ₀.le
        _ ≤ _ := by simp
  have h₁ : (∫⁻ x, F x ^ s ∂m) ≤ 1 + C := by
    refine (lintegral_mono_ae hbound).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one]
    exact add_le_add hm hC
  have h₂ := lintegral_rpow_le_weighted_of_density_lower μ q F hq hF c hc₀ hcfin hc s 1 zero_le_one
  simp only [ENNReal.rpow_one] at h₂
  exact h₂.trans (mul_le_mul_right h₁ _)

/-- The weak derivative formula `M' = M(m+n)` yields the sum of the two
quantities estimated by the conditional fibre bounds. -/
theorem inverse_root_gradient_abs_le (M m n : ℝ) (hM : 0 < M) :
    |-(M * (m + n)) / (2 * (Real.sqrt M)^3)| ≤
      |m / Real.sqrt M| + |n / Real.sqrt M| := by
  have hs := Real.sqrt_pos.mpr hM
  have hMs := Real.sq_sqrt hM.le
  have he : -(M * (m + n)) / (2 * (Real.sqrt M)^3) =
      -(m / Real.sqrt M + n / Real.sqrt M) / 2 := by
    field_simp [hs.ne']
    rw [hMs]
    ring
  rw [he, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (abs_add_le _ _)

end LSV
