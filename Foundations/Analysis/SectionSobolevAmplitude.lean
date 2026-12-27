/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A measurable time envelope for the amplitude of Sobolev sections. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV

/-- The amplitude of a primitive on a bounded interval is bounded by the
(L^p) energies of its value and its derivative. -/
theorem primitive_amplitude_le_spatial_energy {a b p : ℝ} (hab : a < b) (hp : 1 < p)
    (F D : ℝ → ℝ) (hF : Measurable F) (hD : Measurable D)
    (hi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable D volume x y)
    (hFTC : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y - F x = ∫ s in x..y, D s)
    {x : ℝ} (hx : x ∈ Icc a b) :
    let ℓ := volume (Icc a b)
    let e := ∫⁻ y in Icc a b, ENNReal.ofReal |F y| ^ p + ENNReal.ofReal |D y| ^ p
    ENNReal.ofReal |F x| ≤ ((ℓ⁻¹ + 1) * ℓ ^ (1 / Real.conjExponent p)) * (1 + e) ^ (1 / p) := by
  intro ℓ e
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  let d := ∫⁻ y, ENNReal.ofReal |D y| ∂ν
  let f := ∫⁻ y, ENNReal.ofReal |F y| ∂ν
  have hℓ₀ : ℓ ≠ 0 := by
    dsimp [ℓ]
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hℓfin : ℓ ≠ ∞ := by
    dsimp [ℓ]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hholder (G : ℝ → ℝ) (hG : Measurable G) :
      (∫⁻ y, ENNReal.ofReal |G y| ∂ν) ≤
        (∫⁻ y, ENNReal.ofReal |G y| ^ p ∂ν) ^ (1 / p) * ℓ ^ (1 / Real.conjExponent p) := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hp)
      ((continuous_abs.measurable.comp hG).ennreal_ofReal.aemeasurable)
      (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) ν)
    simpa only [Pi.mul_apply, Function.comp_apply, mul_one, ENNReal.one_rpow, lintegral_one,
      ν, Measure.restrict_apply_univ, ℓ] using H
  have hbound {y : ℝ} (hy : y ∈ Icc a b) : ENNReal.ofReal |F x| ≤ ENNReal.ofReal |F y| + d := by
    have hu : uIoc x y ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)
    have hdiff : ENNReal.ofReal |F y - F x| ≤ d := by
      calc
        _ ≤ ∫⁻ z in uIoc x y, ENNReal.ofReal |D z| := by
          rw [hFTC x hx y hy, intervalIntegral.abs_intervalIntegral_eq,
            ← ofReal_integral_eq_lintegral_ofReal (hi x hx y hy).def'.abs
              (ae_of_all _ (fun z => abs_nonneg (D z)))]
          exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
        _ ≤ _ := lintegral_mono_set hu
    have hxF := ENNReal.ofReal_le_ofReal (abs_add_le (F x - F y) (F y))
    rw [sub_add_cancel, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_sub_comm] at hxF
    exact hxF.trans ((add_le_add hdiff (le_refl _)).trans_eq (add_comm _ _))
  have havg : ENNReal.ofReal |F x| * ℓ ≤ f + d * ℓ := by
    have H := lintegral_mono_ae (μ := ν) (show ∀ᵐ y ∂ν,
        ENNReal.ofReal |F x| ≤ ENNReal.ofReal |F y| + d by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hbound hy)
    simpa only [lintegral_add_right _ measurable_const, lintegral_const, ν, Measure.restrict_apply_univ, ℓ, f] using H
  have hdivide : ENNReal.ofReal |F x| ≤ ℓ⁻¹ * f + d := by
    calc
      ENNReal.ofReal |F x| = (ENNReal.ofReal |F x| * ℓ) * ℓ⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hℓ₀ hℓfin, mul_one]
      _ ≤ (f + d * ℓ) * ℓ⁻¹ := mul_le_mul_left havg _
      _ = ℓ⁻¹ * f + d := by
        rw [add_mul, mul_assoc d, ENNReal.mul_inv_cancel hℓ₀ hℓfin, mul_one, mul_comm f]
  let B := (1 + e) ^ (1 / p) * ℓ ^ (1 / Real.conjExponent p)
  have heF : (∫⁻ y, ENNReal.ofReal |F y| ^ p ∂ν) ≤ 1 + e :=
    (lintegral_mono (fun _ => le_self_add)).trans le_add_self
  have heD : (∫⁻ y, ENNReal.ofReal |D y| ^ p ∂ν) ≤ 1 + e :=
    (lintegral_mono (fun _ => le_add_self)).trans le_add_self
  have hp₀ : 0 ≤ 1 / p := by positivity
  have hf : f ≤ B := (hholder F hF).trans (mul_le_mul_left (ENNReal.rpow_le_rpow heF hp₀) _)
  have hd : d ≤ B := (hholder D hD).trans (mul_le_mul_left (ENNReal.rpow_le_rpow heD hp₀) _)
  calc
    _ ≤ ℓ⁻¹ * f + d := hdivide
    _ ≤ ℓ⁻¹ * B + B := add_le_add (mul_le_mul_right hf _) hd
    _ = (ℓ⁻¹ + 1) * B := by rw [add_mul, one_mul]
    _ = _ := by dsimp [B]; ac_rfl

/-- Jointly measurable Sobolev sections admit a nonnegative measurable
amplitude in (L^2) in time, under the mixed energy bound. -/
theorem exists_square_integrable_section_amplitude
    {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {a b p : ℝ} (hab : a < b) (hp : 1 < p)
    (F D : E × ℝ → ℝ) (hF : Measurable F) (hD : Measurable D)
    (hFTC : ∀ᵐ t ∂ν, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable (fun z => D (t,z)) volume x y ∧
        F (t,y) - F (t,x) = ∫ z in x..y, D (t,z))
    (hE : (∫⁻ t, ((1 + ∫⁻ y in Icc a b,
      ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ∞) :
    ∃ A : E → ℝ, Measurable A ∧ (∀ t, 0 ≤ A t) ∧
      (∫⁻ t, (ENNReal.ofReal (A t))^2 ∂ν) ≠ ∞ ∧
      ∀ᵐ t ∂ν, ∀ x ∈ Icc a b, |F (t,x)| ≤ A t := by
  let ℓ := volume (Icc a b)
  let c := (ℓ⁻¹ + 1) * ℓ ^ (1 / Real.conjExponent p)
  let e := fun t => ∫⁻ y in Icc a b, ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p
  let B := fun t => (1 + e t) ^ (1 / p)
  have hel : Measurable e := (((continuous_abs.measurable.comp hF).ennreal_ofReal.pow_const p).add
    ((continuous_abs.measurable.comp hD).ennreal_ofReal.pow_const p)).lintegral_prod_right'
      (ν := volume.restrict (Icc a b))
  have hB : Measurable B := (measurable_const.add hel).pow_const _
  have hℓ₀ : ℓ ≠ 0 := by
    dsimp [ℓ]
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hℓfin : ℓ ≠ ∞ := by
    dsimp [ℓ]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hc : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hℓ₀, ENNReal.one_ne_top⟩)
    (ENNReal.rpow_ne_top_of_nonneg (Real.HolderConjugate.conjExponent hp).symm.one_div_nonneg hℓfin)
  have hBfin : ∀ᵐ t ∂ν, B t ≠ ∞ := by
    filter_upwards [ae_lt_top (hB.pow_const (2 : ℝ)) (by simpa only [ENNReal.rpow_two] using hE)] with t ht
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at ht
    exact (lt_irrefl ∞) ht
  refine ⟨fun t => (c * B t).toReal, (measurable_const.mul hB).ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · have H := lintegral_congr_ae (μ := ν) (show ∀ᵐ t ∂ν,
          (ENNReal.ofReal (c * B t).toReal)^2 = c^2 * (B t)^2 by
        filter_upwards [hBfin] with t ht
        rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc ht), mul_pow])
    rw [H, lintegral_const_mul _ (by simpa only [ENNReal.rpow_two] using hB.pow_const (2 : ℝ))]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) hE
  · filter_upwards [hBfin, hFTC] with t ht hFTC x hx
    have H := primitive_amplitude_le_spatial_energy hab hp (fun y => F (t,y)) (fun y => D (t,y))
      (hF.comp (measurable_const.prodMk measurable_id)) (hD.comp (measurable_const.prodMk measurable_id))
      (fun x hx y hy => (hFTC x hx y hy).1) (fun x hx y hy => (hFTC x hx y hy).2) hx
    change ENNReal.ofReal |F (t,x)| ≤ c * B t at H
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hc ht) H

/-- The absolutely continuous sections and the separate estimates of
(15.10) supply the primitive identity and the mixed energy used in the
price comparison on each finite time interval. -/
theorem sobolev_primitive_mixed_energy
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    {a b p : ℝ} (hab : a ≤ b) (hp : 0 < p)
    (F D : E × ℝ → ℝ) (hF : Measurable F) (hD : Measurable D)
    (hFTC : ∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => F (t,x)) a b ∧
      (fun x => D (t,x)) =ᵐ[volume.restrict (Ioc a b)] deriv (fun x => F (t,x)))
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hA : ∀ᵐ t ∂ν, (∫⁻ y in Ioc a b, ENNReal.ofReal |F (t,y)| ^ p) ≤ C)
    (hB : (∫⁻ t, (∫⁻ y in Ioc a b, ENNReal.ofReal |D (t,y)| ^ p) ^ (2 / p) ∂ν) ≠ ∞) :
    (∀ᵐ t ∂ν, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable (fun z => D (t,z)) volume x y ∧
        F (t,y) - F (t,x) = ∫ z in x..y, D (t,z)) ∧
      (∫⁻ t, ((1 + ∫⁻ y in Icc a b,
        ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ∞ := by
  constructor
  · filter_upwards [hFTC] with t ⟨hAC, hDeriv⟩ x hx y hy
    have hu := uIcc_subset_Icc hx hy
    have hAC' := hAC.mono (by simpa only [uIcc_of_le hab] using hu)
    have hD' : (fun z => D (t,z)) =ᵐ[volume.restrict (uIoc x y)] deriv (fun z => F (t,z)) :=
      ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIoc_of_uIcc_subset_uIcc (by simpa only [uIcc_of_le hab] using hu))
      (show (fun z => D (t,z)) =ᵐ[volume.restrict (uIoc a b)] _ by
        simpa only [uIoc_of_le hab] using hDeriv)
    exact ⟨hAC'.intervalIntegrable_deriv.congr_ae hD'.symm,
      hAC'.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae_restrict hD'.symm)⟩
  · let A := fun t => ∫⁻ y in Ioc a b, ENNReal.ofReal |F (t,y)| ^ p
    let B := fun t => ∫⁻ y in Ioc a b, ENNReal.ofReal |D (t,y)| ^ p
    let r := 2 / p
    let K : ℝ≥0∞ := (2 : ℝ≥0∞)^r
    let c := (1 + C)^r
    have hr : 0 ≤ r := by positivity
    have hK : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr (by norm_num)
    have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC⟩)
    have hDm : Measurable (fun w : E × ℝ => ENNReal.ofReal |D w| ^ p) :=
      (continuous_abs.measurable.comp hD).ennreal_ofReal.pow_const p
    have hBm : Measurable B := hDm.lintegral_prod_right' (ν := volume.restrict (Ioc a b))
    have hconst : (∫⁻ _ : E, c ∂ν) ≠ ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top hc (measure_ne_top _ _)
    have hFin : (∫⁻ t, K * (c + B t ^ r) ∂ν) ≠ ∞ := by
      have hm : Measurable (fun t => c + B t ^ r) := measurable_const.add (hBm.pow_const r)
      rw [lintegral_const_mul _ hm,
        lintegral_add_left (show Measurable (fun _ : E => c) from measurable_const)]
      exact ENNReal.mul_ne_top hK (ENNReal.add_ne_top.mpr ⟨hconst, hB⟩)
    apply ne_top_of_le_ne_top hFin
    apply lintegral_mono_ae
    filter_upwards [hA] with t ht
    have hFm : Measurable (fun y => ENNReal.ofReal |F (t,y)| ^ p) :=
      ((continuous_abs.measurable.comp hF).ennreal_ofReal.pow_const p).comp
        (measurable_const.prodMk measurable_id)
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show 1 / p * 2 = r by dsimp [r]; ring,
      ← restrict_Ioc_eq_restrict_Icc,
      lintegral_add_left hFm]
    change (1 + (A t + B t)) ^ r ≤ K * (c + B t ^ r)
    rw [← add_assoc]
    exact (ENNReal.rpow_le_rpow (add_le_add (add_le_add (le_refl 1) ht) (le_refl _)) hr).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (1 + C) (B t) hr)

end LSV
