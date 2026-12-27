/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.ActualRawPricePerspective
import LSV.StrongExistence.ReciprocalMomentBudget

/-! The centered part of the reciprocal-moment derivative on the
actual selected periodic fibres. -/

open MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit}

/-- Conditional centering and its Cauchy--Schwarz estimate for the raw
price derivative reconstructed on the periodic density. -/
theorem DissipationRepresentative.actual_reciprocal_centered_fibre
    (r : S.DissipationRepresentative L) (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w, L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0 < amin) (ha : ∀ t ∈ Icc 0 g.T, ∀ x, amin ≤ g.a (t,x)) :
    ∀ᵐ t ∂activeTimeMeasure g.T, ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      let q := g.q (t,x)
      let M := g.limitConditionalMoment L.density (t,x)
      let m := S.rawPriceDerivativeMean L D (t,x)-g.qx (t,x)/q
      let ν := volume.restrict (Icc 0 g.initial.Ly)
      (m / Real.sqrt M)^2 ≤
        ((∫ y, (g.timeV (t,(x,y)))⁻¹*L.density (t,(x,y)) ∂ν)/q) *
        ((∫ y, L.density (t,(x,y))*S.actualPriceWeight L (t,(x,y)) *
          (S.rawCenteredPriceScore L D (t,(x,y)))^2 ∂ν)/q) := by
  let ξ := volume.restrict (Icc 0 g.initial.Lx)
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  have hmass := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hmass,S.actual_raw_price_marginal_derivative L D hw,
    r.actual_centered_price_score_energy hg D hw hz amin hmin ha,
    ae_restrict_mem measurableSet_Ioc] with t hp hD hpos hmass hmargin hE ht
  let F := fun z : ℝ × ℝ => g.timeV (t,z)
  have hFc : Continuous F := (g.coeff t).sV.continuous
  have hF (z : ℝ × ℝ) : 0 < F z := (g.coeff t).pV z
  have hiFc : Continuous (fun z => (F z)⁻¹) := hFc.inv₀ (fun z => (hF z).ne')
  have hbounded (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      ∃ C, ∀ᵐ z ∂ξ.prod ν, ‖f z‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C,(rectangleMeasure_ae_mem _ _).mono (fun z hz => hC z hz)⟩
  obtain ⟨A,hA⟩ := hbounded F hFc
  obtain ⟨B,hB⟩ := hbounded _ hiFc
  have hVp := hp.bdd_mul hFc.aestronglyMeasurable hA
  have hVi := hp.bdd_mul hiFc.aestronglyMeasurable hB
  have hVD := hD.bdd_mul hFc.aestronglyMeasurable hA
  filter_upwards [hp.prod_right_ae,hD.prod_right_ae,Measure.ae_ae_of_ae_prod hpos,
    hmass,hmargin,hVp.prod_right_ae,hVi.prod_right_ae,hVD.prod_right_ae,hE.1.prod_right_ae]
    with x hpx hDx hp₀ hmq hmx hvp hvi hvd hEx
  dsimp only
  let p := fun y => L.density (t,(x,y))
  let V := fun y => F (x,y)
  let q := g.q (t,x)
  let M := g.limitConditionalMoment L.density (t,x)
  let s := g.qx (t,x)/q
  let m₀ := S.rawPriceDerivativeMean L D (t,x)
  let σ := fun y => D (t,(x,y))/p y
  let f := fun y => σ y-s
  let u := normalizedDensityMeasure ν p q
  have hq : 0 < q := g.positive_q t (Ioc_subset_Icc_self ht) x
  letI : IsProbabilityMeasure u := normalizedDensity_probability ν p q hq hpx hp₀ hmq
  have hσ (y : ℝ) : σ y*p y = D (t,(x,y)) := by
    by_cases h : p y=0
    · simp [σ,h,hz (t,(x,y)) h]
    · exact div_mul_cancel₀ _ h
  have hσp : Integrable (fun y => σ y*p y) ν := hDx.congr (ae_of_all _ (fun y => (hσ y).symm))
  have hpS : Integrable (fun y => s*p y) ν := hpx.const_mul s
  have hfp : Integrable (fun y => f y*p y) ν := by
    simp only [f,sub_mul]
    exact hσp.sub hpS
  have hVfp : Integrable (fun y => (V y*f y)*p y) ν := by
    apply (hvd.sub (hvp.const_mul s)).congr
    exact ae_of_all _ (fun y => by
      change V y*D (t,(x,y))-s*(V y*p y) = (V y*f y)*p y
      rw [← hσ y]
      dsimp only [f]
      ring)
  have hVo := normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ V hvp
  have hVio := normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ (fun y => (V y)⁻¹) hvi
  have hfo := normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ f hfp
  have hVfo := normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀ (fun y => V y*f y) hVfp
  have hν (g : ℝ → ℝ) : (∫ y,g y ∂u) = (∫ y,g y*p y ∂ν)/q :=
    normalizedDensity_integral ν p q hq hpx hp₀ g
  have hfs : (∫ y,f y ∂u) = 0 := by
    rw [hν]
    simp only [f,sub_mul]
    rw [integral_sub hσp hpS,integral_const_mul,hmq]
    simp_rw [hσ]
    rw [hmx]
    dsimp only [s]
    field_simp [hq.ne']
    <;> ring
  have hM : (∫ y,V y ∂u) = M := hν V
  have hM₀ : 0 < M := hM ▸ probability_positive_mean V hVo (ae_of_all _ (fun y => hF (x,y)))
  have hmean : (∫ y,(V y/M)*f y ∂u) = m₀-s := by
    rw [hν]
    have hsplit : (fun y => V y/M*f y*p y) =
      fun y => (V y*D (t,(x,y))-s*(V y*p y))/M := by
      funext y
      rw [← hσ y]
      dsimp only [f]
      ring
    simp_rw [hsplit,integral_div]
    rw [integral_sub hvd (hvp.const_mul s),integral_const_mul]
    have hA : (∫ y,V y*p y ∂ν) = M*q := by
      rw [← hM,hν,div_mul_cancel₀ _ hq.ne']
    have hA' : S.rawVarianceMoment L (t,x) = M*q := hA
    rw [hA]
    unfold m₀ rawPriceDerivativeMean
    rw [hA']
    field_simp [hM₀.ne', hq.ne']
    simp only [F,ClassicalPeriodicScalarCurve.timeV]
  have hEeq (y : ℝ) : (V y/M)*(f y-(m₀-s))^2*p y =
      L.density (t,(x,y))*S.actualPriceWeight L (t,(x,y))*(S.rawCenteredPriceScore L D (t,(x,y)))^2 := by
    dsimp only [actualPriceWeight,rawCenteredPriceScore,F,p,V,M,σ,f,m₀]
    ring
  have hEi : Integrable (fun y => (V y/M)*(f y-(m₀-s))^2*p y) ν :=
    hEx.congr (ae_of_all _ (fun y => (hEeq y).symm))
  have hEo := normalizedDensity_integrable_of_weighted ν p q hq hpx hp₀
    (fun y => (V y/M)*(f y-(m₀-s))^2) hEi
  have h := reciprocal_moment_centered_fibre u V f (ae_of_all _ (fun y => hF (x,y))) hVo hVio hfo hfs hVfo
  simp only [hM,hmean] at h
  specialize h hEo
  rw [hν, hν] at h
  simp_rw [hEeq] at h
  exact h

end LSV.ClassicalSelectedFiniteDensitySequence

namespace LSV.ClassicalSelectedFiniteDensitySequence

open scoped Interval

variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit}

/-- The nonnegative integrable centered energy density built from
the compensated price flux represents the raw conditional energy
on every almost-everywhere time slice. -/
theorem DissipationRepresentative.actual_reciprocal_centered_energy_strip
    (r : S.DissipationRepresentative L) (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w, L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0 < amin) (ha : ∀ t ∈ Icc 0 g.T, ∀ x, amin ≤ g.a (t,x))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ ≤ g.T) :
    let E := fun w => ((r.centeredDx w)^2 / S.limitCenteredPriceInverseDensity L w) /
      g.a (w.1,w.2.1)
    let κ := volume.restrict (Ioc δ g.T)
    let ν := rectangleMeasure g.initial.Lx g.initial.Ly
    Integrable E (κ.prod ν) ∧ (∫ w,E w ∂κ.prod ν) ≤ (∫ t in δ..g.T,r.timeEnergy t)/amin ∧
      (∀ᵐ t ∂κ, ∀ᵐ z ∂ν, E (t,z) =
        L.density (t,z)*S.actualPriceWeight L (t,z)*(S.rawCenteredPriceScore L D (t,z))^2) := by
  intro E κ ν
  have hsub : Ioc δ g.T ⊆ Ioc (0 : ℝ) g.T := fun _ ht => ⟨hδ.trans ht.1,ht.2⟩
  have hκ : κ ≤ activeTimeMeasure g.T := Measure.restrict_mono hsub le_rfl
  have hm : κ.prod ν ≤ activeRectMeasure g.T g.initial.Lx g.initial.Ly := Measure.prod_mono hκ le_rfl
  have hA : Continuous (fun w : ℝ × (ℝ × ℝ) => (g.a (w.1,w.2.1))⁻¹) :=
    (g.smooth_a.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).inv₀
      (fun w => (g.positive_a w.1 w.2.1).ne')
  have hB : ∀ᵐ w ∂κ.prod ν, ‖(g.a (w.1,w.2.1))⁻¹‖ ≤ amin⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := δ) (b := g.T)))] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (g.positive_a w.1 w.2.1).le)]
    exact inv_anti₀ hmin (ha w.1 ⟨(hδ.trans hw.1).le,hw.2⟩ w.2.1)
  have hI : Integrable E (κ.prod ν) := ((r.ix.mono_measure hm).bdd_mul hA.aestronglyMeasurable hB).congr
    (ae_of_all _ (fun w => by simp only [E,DissipationRepresentative.centeredDx,div_eq_mul_inv]; ring))
  have he : ∀ᵐ t ∂κ, ∀ᵐ z ∂ν, E (t,z) =
      L.density (t,z)*S.actualPriceWeight L (t,z)*(S.rawCenteredPriceScore L D (t,z))^2 := by
    filter_upwards [(r.actual_centered_price_energy_identity D hw hz).filter_mono (ae_mono hκ)] with t ht
    filter_upwards [ht] with z hz
    dsimp only [E]
    rw [hz]
    field_simp [(g.positive_a t z.1).ne']
  refine ⟨hI,?_,he⟩
  rw [integral_prod E hI,intervalIntegral.integral_of_le hδT,← integral_div]
  refine integral_mono_ae hI.integral_prod_left ((r.timeEnergy_integrable.mono_measure hκ).div_const amin) ?_
  filter_upwards [he,(r.actual_centered_price_score_energy hg D hw hz amin hmin ha).filter_mono (ae_mono hκ)]
    with t ht hE
  rw [integral_congr_ae ht]
  exact hE.2

end LSV.ClassicalSelectedFiniteDensitySequence
