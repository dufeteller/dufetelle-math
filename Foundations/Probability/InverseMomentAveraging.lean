/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Negative moments of averages, by Hölder's inequality. -/

open Real MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- A positive integrable field on a probability space has inverse
power of its average bounded by the average of its inverse power. The
Hölder proof allows the field to approach zero. -/
theorem inverse_rpow_integral_le_integral_inverse_rpow
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Ω → ℝ} (hV : Measurable V) (hV₀ : ∀ᵐ ω ∂μ, 0 < V ω)
    (hVi : Integrable V μ) {q : ℝ} (hq : 0 < q)
    (hIq : Integrable (fun ω => (V ω)^(-q)) μ) :
    (∫ ω, V ω ∂μ)^(-q) ≤ ∫ ω, (V ω)^(-q) ∂μ := by
  let p := (q+1)/q
  let r := q+1
  let A := fun ω => (V ω)^(1/p)
  let B := fun ω => (V ω)^(-q/r)
  have hr : 1 < r := by change 1 < q+1; linarith
  have hr₀ := zero_lt_one.trans hr
  have hp : 1 < p := (lt_div_iff₀ hq).2 (by rw [one_mul]; linarith)
  have hp₀ := zero_lt_one.trans hp
  have hpr : p.HolderConjugate r := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hp,?_⟩
    dsimp only [p,r]
    field_simp [hq.ne',hr₀.ne']
  have hA₁ : ∀ᵐ ω ∂μ, (A ω)^p = V ω := by
    filter_upwards [hV₀] with ω hw
    rw [show A ω = (V ω)^(1/p) from rfl,← Real.rpow_mul hw.le,one_div_mul_cancel hp₀.ne',Real.rpow_one]
  have hB₁ : ∀ᵐ ω ∂μ, (B ω)^r = (V ω)^(-q) := by
    filter_upwards [hV₀] with ω hw
    rw [show B ω = (V ω)^(-q/r) from rfl,← Real.rpow_mul hw.le,div_mul_cancel₀ _ hr₀.ne']
  have hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω := hV₀.mono fun ω hw => Real.rpow_nonneg hw.le _
  have hB₀ : ∀ᵐ ω ∂μ, 0 ≤ B ω := hV₀.mono fun ω hw => Real.rpow_nonneg hw.le _
  have hAlp : MemLp A (ENNReal.ofReal p) μ := by
    have hm : Measurable A := hV.pow_const _
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hp₀.le]
    apply hVi.congr
    filter_upwards [hA₀,hA₁] with ω h₁ h₂
    rw [Real.norm_of_nonneg h₁,h₂]
  have hBlp : MemLp B (ENNReal.ofReal r) μ := by
    have hm : Measurable B := hV.pow_const _
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hr₀.le]
    apply hIq.congr
    filter_upwards [hB₀,hB₁] with ω h₁ h₂
    rw [Real.norm_of_nonneg h₁,h₂]
  have hProd : (fun ω => A ω*B ω) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hV₀] with ω hw
    dsimp only [A,B]
    rw [← Real.rpow_add hw]
    have he : 1/p + -q/r = 0 := by
      dsimp only [p,r]
      field_simp [hq.ne',hr₀.ne']
      ring
    rw [he,Real.rpow_zero]
  let m := ∫ ω, V ω ∂μ
  let M := ∫ ω, (V ω)^(-q) ∂μ
  have hm₀ : 0 ≤ m := integral_nonneg_of_ae (hV₀.mono fun ω hw => hw.le)
  have hM₀ : 0 ≤ M := integral_nonneg_of_ae (hV₀.mono fun ω hw => Real.rpow_nonneg hw.le _)
  have h : 1 ≤ m^(1/p)*M^(1/r) := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpr hA₀ hB₀ hAlp hBlp
    simpa only [integral_congr_ae hProd,integral_congr_ae hA₁,integral_congr_ae hB₁,
      integral_const,probReal_univ,one_smul] using hh
  have hm : 0 < m := by
    by_contra! hNot
    have he : m = 0 := le_antisymm hNot hm₀
    rw [he,Real.zero_rpow (by positivity : 1/p ≠ 0),zero_mul] at h
    linarith only [h]
  have hPow := Real.rpow_le_rpow zero_le_one h hr₀.le
  have he : 1/p*r = q := by
    dsimp only [p,r]
    field_simp [hq.ne',hr₀.ne']
  rw [Real.one_rpow,Real.mul_rpow (Real.rpow_nonneg hm₀ _) (Real.rpow_nonneg hM₀ _),
    ← Real.rpow_mul hm₀,he,← Real.rpow_mul hM₀,one_div_mul_cancel hr₀.ne',Real.rpow_one] at hPow
  change m^(-q) ≤ M
  rw [Real.rpow_neg hm₀,← one_div]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hm _)).2 (by simpa only [mul_comm] using hPow)

/-- Inverse powers of the time average of a positive factor are
bounded by the time average of the inverse powers, with the exact
interval length in both normalizations. -/
theorem inverse_rpow_interval_average_le {a b : ℝ} (hab : a < b)
    {V : ℝ → ℝ} (hV : Measurable V) (hV₀ : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < V t)
    (hVi : IntervalIntegrable V volume a b) {q : ℝ} (hq : 0 < q)
    (hIq : IntervalIntegrable (fun t => (V t)^(-q)) volume a b) :
    ((∫ t in a..b, V t)/(b-a))^(-q) ≤ (∫ t in a..b, (V t)^(-q))/(b-a) := by
  let Δ := b-a
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let μ : Measure ℝ := (ENNReal.ofReal Δ)⁻¹ • ν
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hν : ν univ = ENNReal.ofReal Δ := by rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  have : IsProbabilityMeasure μ := ⟨by
    change ((ENNReal.ofReal Δ)⁻¹ • ν) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,hν,ENNReal.inv_mul_cancel
      ((ENNReal.ofReal_pos.mpr hΔ).ne') ENNReal.ofReal_ne_top]⟩
  have hPos : ∀ᵐ t ∂μ, 0 < V t :=
    hV₀.filter_mono (Measure.smul_absolutelyContinuous (μ := ν) (c := (ENNReal.ofReal Δ)⁻¹)).ae_le
  have hVν : Integrable V ν := hVi.1
  have hQν : Integrable (fun t => (V t)^(-q)) ν := hIq.1
  have hFinite : (ENNReal.ofReal Δ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ((ENNReal.ofReal_pos.mpr hΔ).ne')
  have hVμ : Integrable V μ := hVν.smul_measure hFinite
  have hQμ : Integrable (fun t => (V t)^(-q)) μ := hQν.smul_measure hFinite
  have h (f : ℝ → ℝ) : (∫ t, f t ∂μ) = (∫ t in a..b, f t)/Δ := by
    rw [show μ = (ENNReal.ofReal Δ)⁻¹ • ν from rfl,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_inv,ENNReal.toReal_ofReal hΔ.le,intervalIntegral.integral_of_le hab.le,
      div_eq_mul_inv,mul_comm]
  simpa only [h,Δ] using inverse_rpow_integral_le_integral_inverse_rpow μ hV hPos hVμ hq hQμ

/-- A uniform inverse-moment bound for the time slices also bounds the
inverse moment of the pathwise normalized time average. -/
theorem integral_inverse_rpow_interval_average_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b)
    (V : ℝ → Ω → ℝ) (hV : Measurable (Function.uncurry V))
    (hVi : Integrable (Function.uncurry V) ((volume.restrict (Ioc a b)).prod μ))
    (hPos : ∀ᵐ z ∂(volume.restrict (Ioc a b)).prod μ, 0 < V z.1 z.2)
    {q M : ℝ} (hq : 0 < q)
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (fun ω => (V t ω)^(-q)) μ ∧
      (∫ ω, (V t ω)^(-q) ∂μ) ≤ M) :
    let H := fun ω => (∫ t in a..b, V t ω)/(b-a)
    Integrable (fun ω => (H ω)^(-q)) μ ∧ (∫ ω, (H ω)^(-q) ∂μ) ≤ M := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let Δ := b-a
  let H := fun ω => (∫ t, V t ω ∂ν)/Δ
  let Q := fun t ω => (V t ω)^(-q)
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hν : ν.real univ = Δ := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal hΔ.le]
  have hQM : Measurable (Function.uncurry Q) := hV.pow_const _
  have hQNN (t : ℝ) : ∀ᵐ ω ∂μ, 0 ≤ V t ω → 0 ≤ Q t ω :=
    ae_of_all _ fun ω hω => Real.rpow_nonneg hω _
  have hQN : ∀ᵐ t ∂ν, ∀ᵐ ω ∂μ, 0 ≤ Q t ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hPos] with t ht
    filter_upwards [ht,hQNN t] with ω hw h
    exact h hw.le
  have hQ : Integrable (Function.uncurry Q) (ν.prod μ) := by
    apply (integrable_prod_iff hQM.aestronglyMeasurable).2
    refine ⟨hSlice.mono fun _ h => h.1,?_⟩
    have hInt : AEStronglyMeasurable (fun t => ∫ ω, ‖Q t ω‖ ∂μ) ν :=
      hQM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply (integrable_const M).mono' hInt
    filter_upwards [hSlice,hQN] with t hsi ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have he : (∫ ω, ‖Q t ω‖ ∂μ) = ∫ ω, Q t ω ∂μ :=
      integral_congr_ae (ht.mono fun ω hw => Real.norm_of_nonneg hw)
    exact he.le.trans hsi.2
  have hPathPos : ∀ᵐ ω ∂μ, ∀ᵐ t ∂ν, 0 < V t ω :=
    (Measure.ae_ae_comm (p := fun (t : ℝ) (ω : Ω) => 0 < V t ω) (measurableSet_lt measurable_const hV)).1 (Measure.ae_ae_of_ae_prod hPos)
  have hPathI := ((integrable_prod_iff' hV.aestronglyMeasurable).1 hVi).1
  have hPathQ := ((integrable_prod_iff' hQM.aestronglyMeasurable).1 hQ).1
  have hH : ∀ᵐ ω ∂μ, (H ω)^(-q) ≤ (∫ t, Q t ω ∂ν)/Δ := by
    filter_upwards [hPathPos,hPathI,hPathQ] with ω hpos hi hqI
    have hi' : IntervalIntegrable (fun t => V t ω) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hi
    have hq' : IntervalIntegrable (fun t => (V t ω)^(-q)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hqI
    have h := inverse_rpow_interval_average_le hab
      (hV.comp (measurable_id.prodMk measurable_const)) hpos hi' hq hq'
    simpa only [H,Q,ν,Δ,Function.comp_apply,Function.uncurry,id_eq,intervalIntegral.integral_of_le hab.le] using h
  have hHM : Measurable H :=
    (hV.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.div_const Δ
  have hQI : Integrable (fun ω => (∫ t, Q t ω ∂ν)/Δ) μ := hQ.integral_prod_right.div_const _
  have hHI : Integrable (fun ω => (H ω)^(-q)) μ :=
    hQI.mono' (hHM.pow_const _).aestronglyMeasurable (by
      filter_upwards [hH,hPathPos] with ω hw hpos
      have hnn : 0 ≤ H ω := div_nonneg
        (integral_nonneg_of_ae (hpos.mono fun _ ht => ht.le)) hΔ.le
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)])
  have hM : (∫ t, ∫ ω, Q t ω ∂μ ∂ν) ≤ Δ*M := by
    have hi := integral_mono_ae hQ.integral_prod_left (integrable_const M) (hSlice.mono fun _ h => h.2)
    simpa only [Function.uncurry,integral_const,hν,smul_eq_mul] using hi
  have hB : (∫ ω, (H ω)^(-q) ∂μ) ≤ M := by
    refine (integral_mono_ae hHI hQI hH).trans ?_
    rw [integral_div,← integral_integral_swap hQ]
    exact (div_le_iff₀ hΔ).2 (hM.trans_eq (mul_comm _ _))
  simpa only [H,ν,Δ,intervalIntegral.integral_of_le hab.le] using And.intro hHI hB

end DufetelleMath.Probability
