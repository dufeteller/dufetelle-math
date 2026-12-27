/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalFibreBudgets
import LSV.StrongExistence.PeriodicReciprocalMomentFibre
import LSV.StrongExistence.PeriodicWeakConditionalMoment
import LSV.Classical.ActualLimitSourceFields
import LSV.Classical.ActualWeakCoercivityEntry

/-! Measurable scalar fibre fields for the actual periodic price
moments. The raw derivative is the Borel representative of the
distributional derivative on the same cell. -/

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

noncomputable def reciprocalVarianceFibre (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  (∫ y in Icc 0 g.initial.Ly, (g.timeV (tx.1,(tx.2,y)))⁻¹*L.density (tx.1,(tx.2,y))) / g.q tx

noncomputable def reciprocalCenteredEnergyFibre (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ) (tx : ℝ × ℝ) : ℝ :=
  (∫ y in Icc 0 g.initial.Ly, L.density (tx.1,(tx.2,y))*S.actualPriceWeight L (tx.1,(tx.2,y))*
    (S.rawCenteredPriceScore L D (tx.1,(tx.2,y)))^2) / g.q tx

theorem reciprocalVarianceFibre_measurable (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) : Measurable (S.reciprocalVarianceFibre L) := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => (g.timeV (e z))⁻¹*L.density (e z)) :=
    ((hg.V.continuous.measurable.inv).mul (Lp.stronglyMeasurable L.density).measurable).comp e.measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div g.continuous_q.measurable

theorem rawPriceDerivativeMean_measurable (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) (D : ℝ × (ℝ × ℝ) → ℝ) (hD : Measurable D) :
    Measurable (S.rawPriceDerivativeMean L D) := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hn : Measurable (fun z : (ℝ × ℝ) × ℝ => g.timeV (e z)*D (e z)) :=
    (hg.V.continuous.measurable.mul hD).comp e.measurable
  have hd : Measurable (fun z : (ℝ × ℝ) × ℝ => g.timeV (e z)*L.density (e z)) :=
    (hg.V.continuous.measurable.mul (Lp.stronglyMeasurable L.density).measurable).comp e.measurable
  exact hn.stronglyMeasurable.integral_prod_right'.measurable.div
    hd.stronglyMeasurable.integral_prod_right'.measurable

theorem reciprocalCenteredEnergyFibre_measurable (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) (D : ℝ × (ℝ × ℝ) → ℝ) (hD : Measurable D) :
    Measurable (S.reciprocalCenteredEnergyFibre L D) := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hp := (Lp.stronglyMeasurable L.density).measurable
  have hM := S.limitConditionalMoment_measurable hg L
  have hcoord : Measurable (fun z : ℝ × (ℝ × ℝ) => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hW : Measurable (S.actualPriceWeight L) := hg.V.continuous.measurable.div (hM.comp hcoord)
  have hσ : Measurable (S.rawCenteredPriceScore L D) :=
    (hD.div hp).sub ((S.rawPriceDerivativeMean_measurable L hg D hD).comp hcoord)
  have hE := ((hp.mul hW).mul (hσ.pow_const 2)).comp e.measurable
  exact hE.stronglyMeasurable.integral_prod_right'.measurable.div g.continuous_q.measurable

/-- Jensen on the exact periodic joint law controls the weighted
inverse conditional moment by the primitive inverse variance integral
of that slice. -/
theorem reciprocalVarianceFibre_periodic_budget (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) (β : ℝ) (hβ : 1 ≤ β) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      let μ := volume.restrict (Icc 0 g.initial.Lx)
      let ν := volume.restrict (Icc 0 g.initial.Ly)
      (∫⁻ x, ENNReal.ofReal (S.reciprocalVarianceFibre L (t,x))^β
        ∂μ.withDensity (fun x => ENNReal.ofReal (g.q (t,x)))) ≤
        ∫⁻ z, ENNReal.ofReal (((g.timeV (t,z))⁻¹)^β*L.density (t,z)) ∂μ.prod ν := by
  have hP := (S.actual_density_active_rect_L1 L).2.1
  have hI := (S.actual_density_active_rect_L1 L).1
  have hmass := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  filter_upwards [hI.prod_right_ae,Measure.ae_ae_of_ae_prod hP,
    Measure.ae_ae_of_ae_prod hmass,ae_restrict_mem measurableSet_Ioc] with t hp hP hmass ht
  dsimp only
  let p := fun z : ℝ × ℝ => L.density (t,z)
  let V := fun z : ℝ × ℝ => g.timeV (t,z)
  let q := fun x => g.q (t,x)
  have hpm : Measurable p := (Lp.stronglyMeasurable L.density).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hVc : Continuous V := (g.coeff t).sV.continuous
  have hqm : Measurable q := g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)
  have hpV (z : ℝ × ℝ) : 0 < V z := (g.coeff t).pV z
  have hVinv : Continuous (fun z => (V z)⁻¹) := hVc.inv₀ (fun z => (hpV z).ne')
  have hVp : Continuous (fun z => ((V z)⁻¹)^β) :=
    hVinv.rpow_const (fun _ => Or.inr (by linarith))
  have hi (u : ℝ × ℝ → ℝ) (hu : Continuous u) :
      Integrable (fun z => u z*p z) (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu.continuousOn
    exact hp.bdd_mul hu.aestronglyMeasurable
      ((rectangleMeasure_ae_mem _ _).mono (fun z hz => hC z hz))
  exact inverse_fibre_power_lintegral_le _ _ p V q β hβ hpm hVc.measurable hqm hp hP
    (fun z => (hpV z).le) (ae_of_all _ (g.positive_q t (Ioc_subset_Icc_self ht))) hmass
    (hi _ hVinv) (hi _ hVp)

end LSV.ClassicalSelectedFiniteDensitySequence

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The amplitude of the inverse root is controlled by the same
normalized inverse variance as the centered derivative. -/
theorem reciprocalVarianceFibre_amplitude (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) :
    ∀ᵐ t ∂activeTimeMeasure g.T, ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      ((Real.sqrt (g.limitConditionalMoment L.density (t,x)))⁻¹)^2 ≤
        S.reciprocalVarianceFibre L (t,x) := by
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hp := (S.actual_density_active_rect_L1 L).1
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hm,ae_restrict_mem measurableSet_Ioc] with t hp hp0 hm ht
  let V := fun z : ℝ × ℝ => g.timeV (t,z)
  have hc : Continuous V := (g.coeff t).sV.continuous
  have hpos (z) : 0 < V z := (g.coeff t).pV z
  have hi (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun z => f z * L.density (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
    exact hp.bdd_mul hf.aestronglyMeasurable
      ((rectangleMeasure_ae_mem _ _).mono (fun z hz => hC z hz))
  have hv := hi V hc
  have hvr := hi _ (hc.inv₀ (fun z => (hpos z).ne'))
  filter_upwards [hp.prod_right_ae,hv.prod_right_ae,hvr.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hm] with x hp hv hvr hp0 hm
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let p := fun y => L.density (t,(x,y))
  let v := fun y => V (x,y)
  let q := g.q (t,x)
  let u := normalizedDensityMeasure ν p q
  have hq : 0 < q := g.positive_q t (Ioc_subset_Icc_self ht) x
  letI : IsProbabilityMeasure u := normalizedDensity_probability ν p q hq hp hp0 hm
  have hV := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 v hv
  have hU := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => (v y)⁻¹) hvr
  have hh := reciprocal_moment_amplitude_fibre u v (ae_of_all _ (fun y => hpos (x,y))) hV hU
  rw [normalizedDensity_integral ν p q hq hp hp0 v,
    normalizedDensity_integral ν p q hq hp hp0 (fun y => (v y)⁻¹)] at hh
  exact hh

end LSV.ClassicalSelectedFiniteDensitySequence

namespace LSV.ClassicalSelectedFiniteDensitySequence

open scoped Interval

variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit}

/-- Integration against the prescribed marginal of the selected
rectangular density turns the centered fibre estimate into exactly
the strip dissipation budget used for the closure. -/
theorem DissipationRepresentative.reciprocalCenteredEnergyFibre_periodic_budget
    (r : S.DissipationRepresentative L) (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ) → ℝ) (hD : Measurable D)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w, L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0 < amin) (ha : ∀ t ∈ Icc 0 g.T, ∀ x, amin ≤ g.a (t,x))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ ≤ g.T) :
    let κ := volume.restrict (Ioc δ g.T)
    let ξ := volume.restrict (Icc 0 g.initial.Lx)
    (∫⁻ t, (∫⁻ x, ENNReal.ofReal (S.reciprocalCenteredEnergyFibre L D (t,x)) ∂
      ξ.withDensity (fun x => ENNReal.ofReal (g.q (t,x)))) ∂κ) ≤
      ENNReal.ofReal ((∫ t in δ..g.T,r.timeEnergy t)/amin) := by
  intro κ ξ
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let E := fun w => L.density w*S.actualPriceWeight L w*(S.rawCenteredPriceScore L D w)^2
  have hp := (Lp.stronglyMeasurable L.density).measurable
  have hcoord : Measurable (fun z : ℝ × (ℝ × ℝ) => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hW : Measurable (S.actualPriceWeight L) :=
    hg.V.continuous.measurable.div ((S.limitConditionalMoment_measurable hg L).comp hcoord)
  have hσ : Measurable (S.rawCenteredPriceScore L D) :=
    (hD.div hp).sub ((S.rawPriceDerivativeMean_measurable L hg D hD).comp hcoord)
  have hE : Measurable E := (hp.mul hW).mul (hσ.pow_const 2)
  have hsub : Ioc δ g.T ⊆ Ioc (0 : ℝ) g.T := fun _ h => ⟨hδ.trans h.1,h.2⟩
  have hκ : κ ≤ activeTimeMeasure g.T := Measure.restrict_mono hsub le_rfl
  have hp₀ := (Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1).filter_mono
    (ae_mono hκ)
  have hW₀ := (S.actualPriceWeight_positive hg L).filter_mono (ae_mono hκ)
  have ht := (ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := δ) (b := g.T)))
  have hb : ∀ᵐ t ∂κ,
    (∫⁻ x, ENNReal.ofReal (S.reciprocalCenteredEnergyFibre L D (t,x)) ∂
      ξ.withDensity (fun x => ENNReal.ofReal (g.q (t,x)))) ≤ ENNReal.ofReal (r.timeEnergy t/amin) := by
    filter_upwards [hp₀,hW₀,ht,
      (r.actual_centered_price_score_energy hg D hw hz amin hmin ha).filter_mono (ae_mono hκ)]
      with t hp₀ hW₀ ht hEₜ
    have hpos : ∀ᵐ z ∂ξ.prod ν, 0 ≤ E (t,z) := by
      filter_upwards [hp₀,hW₀] with z hpz hwz
      exact mul_nonneg (mul_nonneg hpz hwz.le) (sq_nonneg _)
    have hq : ∀ᵐ x ∂ξ, 0 < g.q (t,x) :=
      ae_of_all _ (g.positive_q t (Ioc_subset_Icc_self (hsub ht)))
    have hh := fibre_quotient_lintegral_withDensity ξ ν (fun z => E (t,z)) (fun x => g.q (t,x))
      (hE.comp (measurable_const.prodMk measurable_id))
      (g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)) hEₜ.1 hpos hq
    change (∫⁻ x, ENNReal.ofReal (S.reciprocalCenteredEnergyFibre L D (t,x)) ∂
      ξ.withDensity (fun x => ENNReal.ofReal (g.q (t,x)))) = _ at hh
    have hi : Integrable (fun z => E (t,z)) (ξ.prod ν) := hEₜ.1
    rw [hh,← ofReal_integral_eq_lintegral_ofReal hi hpos]
    exact ENNReal.ofReal_le_ofReal hEₜ.2
  have hI : Integrable (fun t => r.timeEnergy t/amin) κ :=
    (r.timeEnergy_integrable.mono_measure hκ).div_const _
  have hp₀ : ∀ᵐ t ∂κ, 0 ≤ r.timeEnergy t/amin :=
    ((r.timeEnergy_nonnegative hg).filter_mono (ae_mono hκ)).mono (fun _ ht => div_nonneg ht hmin.le)
  exact (lintegral_mono_ae hb).trans_eq (by
    rw [← ofReal_integral_eq_lintegral_ofReal hI hp₀,integral_div,
      intervalIntegral.integral_of_le hδT])

end LSV.ClassicalSelectedFiniteDensitySequence
