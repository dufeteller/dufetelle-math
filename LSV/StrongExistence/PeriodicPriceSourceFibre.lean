/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalPriceSourceBudget
import LSV.StrongExistence.ConditionalFibreBudgets
import LSV.ScalarWeakSquareBudget
import LSV.Classical.ActualLimitSourceFields
import LSV.Classical.ActualWeakPriceCentering

/-! The price source in the weak derivative of the actual periodic
conditional moment, with its precise normalization. -/

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

noncomputable def reciprocalPriceSourceFibre (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  ((∫ y in Icc 0 g.initial.Ly, g.timeV (tx.1,(tx.2,y))*g.timeLogX (tx.1,(tx.2,y))^2*
      L.density (tx.1,(tx.2,y))) / g.q tx) / (g.limitConditionalMoment L.density tx)^2

theorem reciprocalPriceSourceFibre_measurable (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) : Measurable (S.reciprocalPriceSourceFibre L) := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      g.timeV (e z)*g.timeLogX (e z)^2*L.density (e z)) :=
    ((hg.V.continuous.measurable.mul ((g.smooth_timeLogX hg).continuous.measurable.pow_const 2)).mul
      (Lp.stronglyMeasurable L.density).measurable).comp e.measurable
  exact (hm.stronglyMeasurable.integral_prod_right'.measurable.div g.continuous_q.measurable).div
    ((S.limitConditionalMoment_measurable hg L).pow_const 2)

theorem limitCovarianceMeanField_borel (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) : Measurable (S.limitCovarianceMeanField L) := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => g.timeV (e z)*g.timeLogX (e z)*L.density (e z)) :=
    ((hg.V.continuous.measurable.mul (g.smooth_timeLogX hg).continuous.measurable).mul
      (Lp.stronglyMeasurable L.density).measurable).comp e.measurable
  exact (hm.stronglyMeasurable.integral_prod_right'.measurable.div g.continuous_q.measurable).div
    (S.limitConditionalMoment_measurable hg L)

theorem reciprocalPriceSourceFibre_bounds
    (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) :
    ∀ᵐ t ∂activeTimeMeasure g.T, ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      let ν := volume.restrict (Icc 0 g.initial.Ly)
      let A := (∫ y, (g.timeV (t,(x,y)))⁻¹^4*L.density (t,(x,y)) ∂ν) / g.q (t,x)
      let B := (∫ y, (g.timeV (t,(x,y)))^2*(g.timeLogX (t,(x,y)))^4*L.density (t,(x,y)) ∂ν) / g.q (t,x)
      let P := S.reciprocalPriceSourceFibre L (t,x)
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ P ∧
        (S.limitCovarianceMeanField L (t,x) / Real.sqrt (g.limitConditionalMoment L.density (t,x)))^2 ≤ P ∧
        P^2 ≤ A*B := by
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hp := (S.actual_density_active_rect_L1 L).1
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hm,ae_restrict_mem measurableSet_Ioc] with t hp hp0 hm ht
  let V := fun z : ℝ × ℝ => g.timeV (t,z)
  let ell := fun z : ℝ × ℝ => g.timeLogX (t,z)
  have hc : Continuous V := (g.coeff t).sV.continuous
  have he : Continuous ell := (g.smooth_timeLogX hg).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hpos (z) : 0 < V z := (g.coeff t).pV z
  have hi (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun z => f z*L.density (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
    exact hp.bdd_mul hf.aestronglyMeasurable
      ((rectangleMeasure_ae_mem _ _).mono (fun z hz => hC z hz))
  have hiV := (hi V hc).prod_right_ae
  have hi₀ := (hi _ ((hc.inv₀ (fun z => (hpos z).ne')).pow 4)).prod_right_ae
  have hi₁ := (hi _ (hc.mul he)).prod_right_ae
  have hi₂ := (hi _ (hc.mul (he.pow 2))).prod_right_ae
  have hi₄ := (hi _ ((hc.pow 2).mul (he.pow 4))).prod_right_ae
  filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hm,hiV,hi₀,hi₁,hi₂,hi₄]
    with x hpx hp₀ hmx hV hi₀ hi₁ hi₂ hi₄
  dsimp only
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let p := fun y => L.density (t,(x,y))
  let v := fun y => V (x,y)
  let l := fun y => ell (x,y)
  let q := g.q (t,x)
  let u := normalizedDensityMeasure ν p q
  have hq : 0 < q := g.positive_q t (Ioc_subset_Icc_self ht) x
  have hv₀ := ae_of_all u (fun y => hpos (x,y))
  letI : IsProbabilityMeasure u := normalizedDensity_probability ν p q hq hpx hp₀ hmx
  have hVu := normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ v hV
  let w := fun y => v y*p y
  let A := ∫ y, w y ∂ν
  have hA₀ : 0 < A := by
    have hh := probability_positive_mean v hVu hv₀
    rw [normalizedDensity_integral ν p q hq hpx hp₀ v] at hh
    exact (div_pos_iff_of_pos_right hq).mp hh
  have hw₀ : ∀ᵐ y ∂ν, 0 ≤ w y := hp₀.mono (fun y hy => mul_nonneg (hpos (x,y)).le hy)
  let j := normalizedDensityMeasure ν w A
  letI : IsProbabilityMeasure j := normalizedDensity_probability ν w A hA₀ hV hw₀ rfl
  have hi₁' : Integrable (fun y => l y*w y) ν := by
    change Integrable (fun y => v y*l y*p y) ν at hi₁
    convert hi₁ using 1
    funext y
    dsimp [w]
    ring
  have hi₂' : Integrable (fun y => (l y)^2*w y) ν := by
    change Integrable (fun y => v y*(l y)^2*p y) ν at hi₂
    convert hi₂ using 1
    funext y
    dsimp [w]
    ring
  have hJ := probability_integral_square_le j l
    (normalizedDensity_integrable_of_weighted ν w A hA₀ hV hw₀ l hi₁')
    (normalizedDensity_integrable_of_weighted ν w A hA₀ hV hw₀ (fun y => (l y)^2) hi₂')
  rw [normalizedDensity_integral ν w A hA₀ hV hw₀ l,
    normalizedDensity_integral ν w A hA₀ hV hw₀ (fun y => (l y)^2)] at hJ
  have hP := conditional_price_source_squared_le u v l hv₀ hVu
    (normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ _ hi₀)
    (normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ _ hi₂)
    (normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ _ hi₄)
  dsimp only at hP
  rw [normalizedDensity_integral ν p q hq hpx hp₀ v,
    normalizedDensity_integral ν p q hq hpx hp₀ (fun y => v y*(l y)^2),
    normalizedDensity_integral ν p q hq hpx hp₀ (fun y => (v y)⁻¹^4),
    normalizedDensity_integral ν p q hq hpx hp₀ (fun y => (v y)^2*(l y)^4)] at hP
  have hJ₁ : (∫ y, l y*w y ∂ν)/A = S.limitCovarianceMeanField L (t,x) := by
    change _ = ((∫ y, v y*l y*p y ∂ν)/q)/(A/q)
    have hh : (fun y => l y*w y) = fun y => v y*l y*p y := by funext y; dsimp [w]; ring
    rw [hh]
    field_simp
  have hJ₂ : (∫ y, (l y)^2*w y ∂ν)/A/(A/q) = S.reciprocalPriceSourceFibre L (t,x) := by
    change _ = ((∫ y, v y*(l y)^2*p y ∂ν)/q)/(A/q)^2
    have hh : (fun y => (l y)^2*w y) = fun y => v y*(l y)^2*p y := by funext y; dsimp [w]; ring
    rw [hh]
    field_simp
  have hM : 0 < A/q := div_pos hA₀ hq
  have hi₀p : 0 ≤ (∫ y, (v y)⁻¹^4*p y ∂ν) / q :=
    div_nonneg (integral_nonneg_of_ae (hp₀.mono (fun y hy =>
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (hpos (x,y)).le) _) hy))) hq.le
  have hi₄p : 0 ≤ (∫ y, (v y)^2*(l y)^4*p y ∂ν) / q :=
    div_nonneg (integral_nonneg_of_ae (hp₀.mono (fun y hy =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hy))) hq.le
  have hJP := div_le_div_of_nonneg_right hJ hM.le
  rw [hJ₂,hJ₁] at hJP
  have hf : (g.limitConditionalMoment L.density (t,x)) = A/q := rfl
  refine ⟨hi₀p,hi₄p,?_,?_,hP⟩
  · exact (div_nonneg (sq_nonneg _) hM.le).trans hJP
  · rw [div_pow,hf,Real.sq_sqrt hM.le]
    exact hJP

/-- The spatial (15.9) integral is bounded by the geometric mean of
the primitive bounds, on the same rectangular density slice. -/
theorem reciprocalPriceSourceFibre_periodic_budget
    (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) (B C : ℝ≥0∞)
    (hPrimitive : ∀ᵐ t ∂activeTimeMeasure g.T,
      let ν := rectangleMeasure g.initial.Lx g.initial.Ly
      Integrable (fun z => (g.timeV (t,z))⁻¹^4*L.density (t,z)) ν ∧
      (∫⁻ z, ENNReal.ofReal ((g.timeV (t,z))⁻¹^4*L.density (t,z)) ∂ν) ≤ B ∧
      Integrable (fun z => (g.timeV (t,z))^2*(g.timeLogX (t,z))^4*L.density (t,z)) ν ∧
      (∫⁻ z, ENNReal.ofReal ((g.timeV (t,z))^2*(g.timeLogX (t,z))^4*L.density (t,z)) ∂ν) ≤ C) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫⁻ x, ENNReal.ofReal (S.reciprocalPriceSourceFibre L (t,x)) ∂
        (volume.restrict (Icc 0 g.initial.Lx)).withDensity (fun x => ENNReal.ofReal (g.q (t,x)))) ≤
        B^(1/2 : ℝ)*C^(1/2 : ℝ) := by
  let μ := volume.restrict (Icc 0 g.initial.Lx)
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  have hp0 := Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [hPrimitive,S.reciprocalPriceSourceFibre_bounds L hg,hp0,
    ae_restrict_mem measurableSet_Ioc] with t hp hfb hp₀ ht
  let q := fun x => g.q (t,x)
  let f := fun z => (g.timeV (t,z))⁻¹^4*L.density (t,z)
  let u := fun z => (g.timeV (t,z))^2*(g.timeLogX (t,z))^4*L.density (t,z)
  let Q := μ.withDensity (fun x => ENNReal.ofReal (q x))
  let A := fun x => ENNReal.ofReal ((∫ y, f (x,y) ∂ν)/q x)
  let D := fun x => ENNReal.ofReal ((∫ y, u (x,y) ∂ν)/q x)
  let P := fun x => ENNReal.ofReal (S.reciprocalPriceSourceFibre L (t,x))
  have htm : Measurable (fun z : ℝ × ℝ => (t,z)) := measurable_const.prodMk measurable_id
  have hqm : Measurable q := g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)
  have hVm := hg.V.continuous.measurable.comp htm
  have hpm := (Lp.stronglyMeasurable L.density).measurable.comp htm
  have hfm : Measurable f := (hVm.inv.pow_const 4).mul hpm
  have hum : Measurable u := ((hVm.pow_const 2).mul
    (((g.smooth_timeLogX hg).continuous.measurable.comp htm).pow_const 4)).mul hpm
  have hmA : Measurable A := (hfm.stronglyMeasurable.integral_prod_right'.measurable.div hqm).ennreal_ofReal
  have hmD : Measurable D := (hum.stronglyMeasurable.integral_prod_right'.measurable.div hqm).ennreal_ofReal
  have hf₀ : ∀ᵐ z ∂μ.prod ν, 0 ≤ f z := by
    filter_upwards [hp₀] with z hz
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ((g.coeff t).pV z).le) _) hz
  have hu₀ : ∀ᵐ z ∂μ.prod ν, 0 ≤ u z := by
    filter_upwards [hp₀] with z hz
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hz
  have hq : ∀ᵐ x ∂μ, 0 < q x := ae_of_all _ (g.positive_q t (Ioc_subset_Icc_self ht))
  have hp2 : ∀ᵐ x ∂Q, P x^2 ≤ A x*D x := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hfb] with x ⟨hA,hD,hP,_,h⟩
    change ENNReal.ofReal (S.reciprocalPriceSourceFibre L (t,x))^2 ≤
      ENNReal.ofReal ((∫ y, f (x,y) ∂ν)/q x)*ENNReal.ofReal ((∫ y, u (x,y) ∂ν)/q x)
    rw [← ENNReal.ofReal_pow hP,← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal h
  have hA := (fibre_quotient_lintegral_withDensity μ ν f q hfm hqm hp.1 hf₀ hq).trans_le hp.2.1
  have hD := (fibre_quotient_lintegral_withDensity μ ν u q hum hqm hp.2.2.1 hu₀ hq).trans_le hp.2.2.2
  exact (conditional_price_source_lintegral_le Q P A D hmA.aemeasurable hmD.aemeasurable hp2).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num)) (ENNReal.rpow_le_rpow hD (by norm_num)))

end LSV.ClassicalSelectedFiniteDensitySequence
