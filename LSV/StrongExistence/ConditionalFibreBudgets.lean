/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.IntegratedConditionalJensen
import LSV.StrongExistence.ReciprocalMomentBudget

/-! Marginal integration of the centered and inverse-moment fibre
budgets with their actual normalization. -/

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

/-- Integrating a normalized fibre against the actual marginal cancels
the normalization, regardless of the choice of coordinate origins. -/
theorem fibre_quotient_lintegral_withDensity
    (f : X × Y → ℝ) (q : X → ℝ) (hf : Measurable f) (hqm : Measurable q)
    (hi : Integrable f (μ.prod ν)) (hf₀ : ∀ᵐ w ∂μ.prod ν, 0 ≤ f w)
    (hq : ∀ᵐ x ∂μ, 0 < q x) :
    (∫⁻ x, ENNReal.ofReal ((∫ y, f (x,y) ∂ν)/q x) ∂μ.withDensity (fun x => ENNReal.ofReal (q x))) =
      ∫⁻ w, ENNReal.ofReal (f w) ∂μ.prod ν := by
  have hm : Measurable (fun x => (∫ y, f (x,y) ∂ν)/q x) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable.div hqm
  rw [lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal hm.ennreal_ofReal,
    lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod hf₀,hq] with x hx hfx hqx
  change ENNReal.ofReal (q x) * ENNReal.ofReal ((∫ y, f (x,y) ∂ν)/q x) =
    ∫⁻ y, ENNReal.ofReal (f (x,y)) ∂ν
  rw [← ENNReal.ofReal_mul hqx.le, mul_div_cancel₀ _ hqx.ne',
    ofReal_integral_eq_lintegral_ofReal hx hfx]

/-- Conditional Jensen for the normalized inverse variance in its
weighted form, for any base and fibre measures used by the construction. -/
theorem inverse_fibre_power_lintegral_le
    (p V : X × Y → ℝ) (q : X → ℝ) (β : ℝ) (hβ : 1 ≤ β)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hp : Integrable p (μ.prod ν)) (hp₀ : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hV : ∀ z, 0 ≤ V z) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hi : Integrable (fun z => (V z)⁻¹*p z) (μ.prod ν))
    (hiβ : Integrable (fun z => ((V z)⁻¹)^β*p z) (μ.prod ν)) :
    let N := Calibration.conditionalMoment (ν := ν) p (fun z => (V z)⁻¹) q
    (∫⁻ x, ENNReal.ofReal (N x)^β ∂μ.withDensity (fun x => ENNReal.ofReal (q x))) ≤
      ∫⁻ z, ENNReal.ofReal (((V z)⁻¹)^β*p z) ∂μ.prod ν := by
  intro N
  have hInv (z : X × Y) : 0 ≤ (V z)⁻¹ := inv_nonneg.mpr (hV z)
  obtain ⟨hn₀,hNi,hNb⟩ := integrated_conditional_power_bound p (fun z => (V z)⁻¹) q β hβ
    hp hp₀ hpm hVm.inv hqm hInv hq hm hi hiβ
  have hNm : Measurable N := conditionalMoment_measurable p (fun z => (V z)⁻¹) q hpm hVm.inv hqm
  rw [lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal (hNm.ennreal_ofReal.pow_const β)]
  have he : ∀ᵐ x ∂μ, ENNReal.ofReal (q x) * ENNReal.ofReal (N x)^β =
      ENNReal.ofReal (q x*(N x)^β) := by
    filter_upwards [hq,hn₀] with x hqx hn
    rw [ENNReal.ofReal_rpow_of_nonneg hn (zero_le_one.trans hβ),← ENNReal.ofReal_mul hqx.le]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he,← ofReal_integral_eq_lintegral_ofReal hNi
    (by filter_upwards [hq,hn₀] with x hqx hn; exact mul_nonneg hqx.le (Real.rpow_nonneg hn _)),
    ← ofReal_integral_eq_lintegral_ofReal hiβ
    (hp₀.mono (fun z hz => mul_nonneg (Real.rpow_nonneg (hInv z) _) hz))]
  exact ENNReal.ofReal_le_ofReal hNb

end LSV

namespace LSV

/-- A nonnegative weighted stripe integral is bounded by the full cell
integral of its translated integrand. -/
theorem lintegral_add_right_restrict_le_cell {l r a L : ℝ}
    (hl : 0 ≤ l+a) (hr : r+a ≤ L) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in Ioc l r, f (x+a)) ≤ ∫⁻ x in Icc 0 L, f x := by
  let e := fun x : ℝ => x+a
  have hm : MeasurePreserving e volume volume := measurePreserving_add_right volume a
  have he : MeasurableEmbedding e := (Homeomorph.addRight a).measurableEmbedding
  have hpre : e ⁻¹' Ioc (l+a) (r+a) = Ioc l r := by
    ext x
    change l+a < x+a ∧ x+a ≤ r+a ↔ l < x ∧ x ≤ r
    simp
  have h := (hm.restrict_preimage_emb he (Ioc (l+a) (r+a))).lintegral_comp hf
  change (∫⁻ x in e ⁻¹' Ioc (l+a) (r+a), f (x+a)) = ∫⁻ x in Ioc (l+a) (r+a), f x at h
  rw [hpre] at h
  have hsub : Ioc (l+a) (r+a) ⊆ Icc 0 L := fun x hx => ⟨hl.trans hx.1.le,hx.2.trans hr⟩
  exact h.le.trans (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)

end LSV

namespace LSV

/-- Almost-everywhere facts on a cell transfer to its translated
compact subintervals. -/
theorem ae_add_right_restrict_of_cell {l r a L : ℝ} {P : ℝ → Prop}
    (hl : 0 ≤ l+a) (hr : r+a ≤ L) (h : ∀ᵐ x ∂volume.restrict (Icc 0 L), P x) :
    ∀ᵐ x ∂volume.restrict (Icc l r), P (x+a) := by
  have hh := (ae_restrict_iff' measurableSet_Icc).mp h
  have hx := (measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae hh
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hx] with x h₁ h₂
  exact h₁ ⟨hl.trans (add_le_add_left h₂.1 a), (add_le_add_left h₂.2 a).trans hr⟩

theorem ofReal_abs_le_rpow_half_product {x a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*b) :
    ENNReal.ofReal |x| ≤ ENNReal.ofReal a ^ (1/2 : ℝ)*ENNReal.ofReal b ^ (1/2 : ℝ) := by
  have hroot := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at hroot
  have hh := ENNReal.ofReal_le_ofReal hroot
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg a), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 1/2),
    ← ENNReal.ofReal_rpow_of_nonneg hb (by norm_num : (0 : ℝ) ≤ 1/2)] at hh
  exact hh

end LSV

namespace LSV

/-- Transport the normalized fibre integral along the price translation,
then restrict the integration to the target strip. -/
theorem lintegral_add_right_withDensity_le_cell {l r a L : ℝ}
    (hl : 0 ≤ l+a) (hr : r+a ≤ L) (f q : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hq : Measurable q) :
    (∫⁻ x, f (x+a) ∂(volume.restrict (Ioc l r)).withDensity (fun x => q (x+a))) ≤
      ∫⁻ x, f x ∂(volume.restrict (Icc 0 L)).withDensity q := by
  have ht : Measurable (fun x : ℝ => x+a) := measurable_id.add_const _
  have hqa : Measurable (fun x => q (x+a)) := hq.comp ht
  have hfa : Measurable (fun x => f (x+a)) := hf.comp ht
  rw [lintegral_withDensity_eq_lintegral_mul _ hqa hfa,
    lintegral_withDensity_eq_lintegral_mul _ hq hf]
  exact lintegral_add_right_restrict_le_cell hl hr (fun x => q x*f x) (hq.mul hf)

end LSV
