/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.StrongRealizationConclusion
import LSV.StrongExistence.Proposition154Exact

/-! The logarithmic equation of a selected weak law follows its strong decoder. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : FactorFirstCoefficients}

/-- Strong realization of the same state and Brownian input paths,
with both equations of (15.6) on the destination basis. -/
def SpecifiedCanonicalFactorFirstWeakLaw.HasStrongLogRealization
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (_hZ : Measurable Z)
    (_hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (_hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (_hZw₀ : ∀ᵐ w ∂ν, (Z w).2 ⟨0,le_rfl,hT.le⟩ = 0)
    (_hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) ν)
    (_hZinit : IdentDistrib (fun w : VectorPath d.T => w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) S.pathLaw ν)
    (_hZincr : ∀ s t, s ≤ t → IdentDistrib (fun w => S.noise w t - S.noise w s)
      (fun w => (Z w).2 t - (Z w).2 s) S.pathLaw ν)
    (_hB : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).1))
    (_hU : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).2)),
    let μ : Measure (VectorPath d.T) := S.pathLaw
    let I := fun (u : VectorPath d.T) => (u ⟨0,le_rfl,hT.le⟩, S.noise u)
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
      d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2)

/-- The selected-law decoder transports the logarithmic integrals by the
same law-preserving pullback as the factor-first equations of Proposition 15.4. -/
theorem SpecifiedCanonicalFactorFirstWeakLaw.has_strong_log_realization
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (hStrong : S.HasStrongRealization (hT := hT))
    (hLog : d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ
      S.pathLaw (relativeCompletedFiltration S.pathLaw (planarNaturalPathFiltration d.T))
      id (fun t w => (S.noise w t).1) (fun t w => (S.noise w t).2)) :
    S.HasStrongLogRealization (hT := hT) M b σ v ρ := by
  intro Ω _ ν _ 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU
  obtain ⟨G,hG,hLaw,hInput,hPast,_⟩ :=
    hStrong ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU
  refine ⟨G,hG,hLaw,hInput,hPast,?_⟩
  let ℱ := relativeCompletedFiltration S.pathLaw.toMeasure (planarNaturalPathFiltration d.T)
  let π := G ∘ Z
  let B := fun t w => (S.noise w t).1
  let U := fun t w => (S.noise w t).2
  have hXa : StronglyAdapted ℱ (fun t (w : VectorPath d.T) => w t) := by
    intro t
    apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration _ _ t)
    exact Filtration.stronglyAdapted_natural
      (fun v => (by fun_prop : Continuous (fun p : VectorPath d.T => p v)).stronglyMeasurable) t
  have heB : ∀ᵐ w ∂ν, ∀ t, B t (π w) = ((Z w).2 t).1 :=
    hInput.mono (fun w hw t => congrArg (fun z : (ℝ × ℝ) × VectorPath d.T => (z.2 t).1) hw)
  have heU : ∀ᵐ w ∂ν, ∀ t, U t (π w) = ((Z w).2 t).2 :=
    hInput.mono (fun w hw t => congrArg (fun z : (ℝ × ℝ) × VectorPath d.T => (z.2 t).2) hw)
  let k := calibratedLogPriceVolatility d.a M v
  have hk := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv
  have hprog := adapted_path_coefficient_progressive ℱ id hXa
  obtain ⟨⟨J,K,hJ,hK,hDrift,hEq⟩,hD,L,hL,hYL⟩ := hLog
  have hJ' := hJ.pullback (hT := hT) S.brownianB.stronglyAdapted
    (fun w => continuous_fst.comp (S.noise w).continuous)
    (hprog (fun z => k z*ρ z) (hk.mul hρ)) π (hG.comp hZ) hLaw hPast
    (relativeCompletedFiltration_idempotent ν 𝒢) _ hB
    (fun w => continuous_fst.comp (Z w).2.continuous) heB
  have hK' := hK.pullback (hT := hT) S.brownianU.stronglyAdapted
    (fun w => continuous_snd.comp (S.noise w).continuous)
    (hprog (fun z => k z*Real.sqrt (1-(ρ z)^2))
      (hk.mul ((measurable_const.sub (hρ.pow_const 2)).sqrt))) π (hG.comp hZ) hLaw hPast
    (relativeCompletedFiltration_idempotent ν 𝒢) _ hU
    (fun w => continuous_snd.comp (Z w).2.continuous) heU
  have hL' := hL.pullback (hT := hT) S.brownianB.stronglyAdapted
    (fun w => continuous_fst.comp (S.noise w).continuous)
    (hprog (fun z => σ (z.1,z.2.2)) (hσ.comp (measurable_fst.prodMk measurable_snd.snd)))
    π (hG.comp hZ) hLaw hPast (relativeCompletedFiltration_idempotent ν 𝒢) _ hB
    (fun w => continuous_fst.comp (Z w).2.continuous) heB
  rw [← hLaw.map_eq] at hDrift hEq hD hYL
  exact ⟨⟨J ∘ π,K ∘ π,hJ',hK',ae_of_ae_map hLaw.aemeasurable hDrift,
    ae_of_ae_map hLaw.aemeasurable hEq⟩,ae_of_ae_map hLaw.aemeasurable hD,
    L ∘ π,hL',ae_of_ae_map hLaw.aemeasurable hYL⟩

/-- Restricted uniqueness in the logarithmic equation, obtained by applying
Itô's formula and the selected-law comparison on its physical domain. -/
theorem SpecifiedCanonicalFactorFirstWeakLaw.log_pathwise_unique_at_price_curve
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c)
    (I : Set ℝ)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (hGap : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → |ρ (t,(x,y))| ≤ 1)
    (hCoef : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I →
      let k := Real.exp x * calibratedLogPriceVolatility d.a M v (t,(x,y))
      k * ρ (t,(x,y)) = c.priceB (t,(x,y)) ∧
      k * Real.sqrt (1 - ρ (t,(x,y))^2) = c.priceU (t,(x,y)) ∧
      b (t,y) = c.factorDrift (t,y) ∧ σ (t,y) = c.factorDiffusion (t,y))
    (hUnique : S.HasPathwiseUniquenessIn (hT := hT) I) :
    d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le M b σ v ρ I
      (fun t => S.pathLaw.map (fun w : VectorPath d.T => (w (scalarTimeClamp d.T hT.le t)).1)) := by
  intro Ω _ μ _ ℱ B U hB hU hBc hUc hpair X Y hXa hYa hX hY hinit hPos hMarg
  let ℱc := relativeCompletedFiltration μ ℱ
  have hc : relativeCompletedFiltration μ ℱc = ℱc := relativeCompletedFiltration_idempotent μ ℱ
  have hpairc (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
      let A := fun w => (B t w-B s w,U t w-U s w)
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱc s) (MeasurableSpace.comap A inferInstance) μ ∧
        HasLaw A ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ :=
    ⟨indep_relativeAeSigma_left μ _ _ (hpair s t hst).1,(hpair s t hst).2⟩
  have hBU := brownian_product_martingale_of_vector_increments μ ℱc B U
    hB.relativeCompleted hU.relativeCompleted hpairc
  let ρ' := fun z => clip 1 (ρ z)
  have hρ' : Measurable ρ' := (continuous_clip 1).measurable.comp hρ
  have hbound (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) : |ρ' (t.val,z)| ≤ 1 :=
    clip_abs_le _ _ zero_le_one
  have hConvert (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t w => Z w t))
      (hZ : d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ μ ℱ Z B U)
      (hPosZ : ∀ᵐ w ∂μ, ∀ t, (Z w t).2 ∈ I) :
      d.HasSpecifiedFactorFirstEquations hT.le c μ ℱc Z B U := by
    have hZc : StronglyAdapted ℱc (fun t w => Z w t) :=
      fun t => (hZa t).mono (le_relativeCompletedFiltration μ ℱ t)
    have hρe (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) (hz : z.2 ∈ I) :
        ρ (t.val,z) = ρ' (t.val,z) := (clip_eq _ _ (hGap t.val t.2 z.1 z.2 hz)).symm
    have hLog := (hZ.relativeCompleted (hT := hT) hZa hB hU hBc hUc hM hσ hv hρ).congr_correlation
      (hT := hT) hc hZc hM hv hρ' (hPosZ.mono (fun w hw t => hρe t (Z w t) (hw t)))
    obtain ⟨J,K,L,hJ,hK,hL,hE⟩ := hLog.exponential (hT := hT) hc Z hZc B U
      hB.relativeCompleted hU.relativeCompleted hBc hUc hBU M b σ v ρ' hM hb hσ hv hρ'
      (fun t w => hbound t (Z w t))
    let c' := FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ' d.a_measurable hM hb hσ hv hρ'
    have he (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) (hz : z.2 ∈ I) :
        c'.priceB (t.val,z) = c.priceB (t.val,z) ∧ c'.priceU (t.val,z) = c.priceU (t.val,z) ∧
        c'.factorDrift (t.val,z.2) = c.factorDrift (t.val,z.2) ∧
        c'.factorDiffusion (t.val,z.2) = c.factorDiffusion (t.val,z.2) := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hCoef t.val t.2 z.1 z.2 hz
      refine ⟨?_,?_,h₃,h₄⟩
      · rw [← h₁, hρe t z hz]
        simp only [c',FactorFirstCoefficients.ofCalibrated,factorFirstPricePrefactor,
          factorFirstCorrelation,Prod.smul_fst,smul_eq_mul,calibratedLogPriceVolatility]
        ring
      · rw [← h₂,hρe t z hz]
        simp only [c',FactorFirstCoefficients.ofCalibrated,factorFirstPricePrefactor,
          factorFirstCorrelation,Prod.smul_snd,smul_eq_mul,calibratedLogPriceVolatility]
        ring
    have hp := adapted_path_coefficient_progressive ℱc Z hZc
    have hJ' := hJ.congr_integrand_path_ae hc
      (d.progressiveRealExtension_measurable hT.le ℱc _ (hp c.priceB c.priceB_measurable))
      (hPosZ.mono (fun w hw => ae_of_all _ (fun s => (he _ _ (hw _)).1)))
    have hK' := hK.congr_integrand_path_ae hc
      (d.progressiveRealExtension_measurable hT.le ℱc _ (hp c.priceU c.priceU_measurable))
      (hPosZ.mono (fun w hw => ae_of_all _ (fun s => (he _ _ (hw _)).2.1)))
    have hL' := hL.congr_integrand_path_ae hc
      (d.progressiveRealExtension_measurable hT.le ℱc _
        (hp (fun z => c.factorDiffusion (z.1,z.2.2))
          (c.factorDiffusion_measurable.comp (measurable_fst.prodMk measurable_snd.snd))))
      (hPosZ.mono (fun w hw => ae_of_all _ (fun s => (he _ _ (hw _)).2.2.2)))
    refine ⟨J,K,L,hJ',hK',hL',?_⟩
    filter_upwards [hE,hPosZ] with w hw hwpos t
    refine ⟨(hw t).1,?_⟩
    have hD : planarPathCoefficientIntegral (fun z => c'.factorDrift (z.1,z.2.2))
        d.T hT.le t.val (Z w) =
        planarPathCoefficientIntegral (fun z => c.factorDrift (z.1,z.2.2)) d.T hT.le t.val (Z w) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      let u := scalarTimeClamp d.T hT.le s
      have hh := (he u (Z w u) (hwpos u)).2.2.1
      rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2.trans t.2.2⟩] at hh
      exact hh
    rw [← hD]
    exact (hw t).2
  exact hUnique μ ℱc hc X Y
    (fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t))
    (fun t => (hYa t).mono (le_relativeCompletedFiltration μ ℱ t))
    B U hB.relativeCompleted hU.relativeCompleted hBc hUc hBU
    (hConvert X hXa hX (hPos.mono (fun _ hw t => (hw t).1)))
    (hConvert Y hYa hY (hPos.mono (fun _ hw t => (hw t).2))) hinit hPos
    (hMarg.mono (fun t ht => ht.1.trans
      (ProbabilityMeasure.toMeasure_map S.pathLaw)))
    (hMarg.mono (fun t ht => ht.2.trans
      (ProbabilityMeasure.toMeasure_map S.pathLaw)))

end LSV.OriginalLSVCoefficientValues
