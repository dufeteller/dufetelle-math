/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CalibratedScalarMarginal
import LSV.StrongExistence.ArbitraryFactorFirstRotation

/-! Proposition 15.4 in the original logarithmic price representation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 4400000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Restricted pathwise uniqueness for genuine solutions of (15.6). -/
def FactorFirstLogPathwiseUniqueAtPriceCurve (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (I : Set ℝ) (q : ℝ → ProbabilityMeasure ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)),
    ∀ B U : Icc (0 : ℝ) d.T → Ω → ℝ,
      FiniteHorizonBrownian d.T hT μ ℱ B → FiniteHorizonBrownian d.T hT μ ℱ U →
      (∀ w, Continuous (B · w)) → (∀ w, Continuous (U · w)) →
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let A := fun w => (B t w-B s w,U t w-U s w)
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap A inferInstance) μ ∧
          HasLaw A ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) →
      ∀ X Y : Ω → VectorPath d.T,
        StronglyAdapted ℱ (fun t w => X w t) → StronglyAdapted ℱ (fun t w => Y w t) →
        d.HasCalibratedFactorFirstLogEquations hT M b σ v ρ μ ℱ X B U →
        d.HasCalibratedFactorFirstLogEquations hT M b σ v ρ μ ℱ Y B U →
        (∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT⟩ = Y w ⟨0,le_rfl,hT⟩) →
        (∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I ∧ (Y w t).2 ∈ I) →
        (∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
          μ.map (fun w => (X w (scalarTimeClamp d.T hT t)).1) = (q t : Measure ℝ) ∧
          μ.map (fun w => (Y w (scalarTimeClamp d.T hT t)).1) = (q t : Measure ℝ)) →
        X =ᵐ[μ] Y

/-- A calibrated weak law given by its original correlated log-price SDE
admits a strong realization of (15.6) with the same joint law. For the fixed
conditional moment, pathwise uniqueness holds at the prescribed price curve. -/
private theorem proposition154_of_global_correlation_bound
    (I : Set ℝ) (hI : IsOpen I)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hρbound : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ r)
    (hLocal : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ I →
      ∃ V Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 d.T, ∀ x x' y, (x,y) ∈ K → (x',y) ∈ K →
        |Real.sqrt (v (t,(x,y)))| ≤ V ∧
        |Real.sqrt (v (t,(x,y))) - Real.sqrt (v (t,(x',y)))| ≤ Lv * |x-x'| ∧
        |ρ (t,(x,y)) - ρ (t,(x',y))| ≤ Lr * |x-x'|)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hDa : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (haCont : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hMixed : HasInverseRootMixedSobolev d.T (fun w => (Real.sqrt (M w))⁻¹) p)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (A B : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (J L : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility d.a M v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift d.a M v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
    (Qprice : ℝ → ProbabilityMeasure ℝ) (hQprice : Continuous Qprice)
    (hCal : HasScalarWeakEquationWithDrift Qprice d.a (fun z => -d.a z / 2) d.T)
    (hMarg : ∀ t ∈ Icc 0 d.T, (Qprice t : Measure ℝ) =
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1))
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZB : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let c := FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ
    d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c I →
    d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le M b σ v ρ I Qprice ∧
    ∃ W : Ω₀ → VectorPath d.T, (∀ w t, (W w t).1 = B w t) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t w => (W w t).1) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t w => (W w t).2) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (relativeCompletedFiltration μ ℱ s)
          (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
          HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
      let Q := μ.map (fun w => (X w,W w))
      ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
        let π := fun w => (G (Z w),(Z w).2)
        let 𝒢c := relativeCompletedFiltration ν 𝒢
        HasLaw π Q ν ∧ (jointFactorInput hT.le ∘ π) =ᵐ[ν] Z ∧
        (∀ t, Measurable[𝒢c t,relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t] π) ∧
        d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ ν 𝒢c (G ∘ Z)
          (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro c huniq
  let ℱc := relativeCompletedFiltration μ ℱ
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let k := calibratedLogPriceVolatility d.a M v
  let bₓ := calibratedLogPriceDrift d.a M v
  have hk : Measurable k := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv
  have hbₓ : Measurable bₓ := (hk.pow_const 2).neg.div_const 2
  have hrBound : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → |ρ (t,(x,y))| ≤ r :=
    fun t ht x y _ => hρbound t ht (x,y)
  let x (w : Ω₀) : C(Icc (0 : ℝ) d.T,ℝ) := ContinuousMap.fst.comp (X w)
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (hX t).stronglyMeasurable
  have hXc : StronglyAdapted ℱc (fun t w => X w t) :=
    fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t)
  have hprog := adapted_path_coefficient_progressive ℱ X hXa k hk
  have hLprog := adapted_path_coefficient_progressive ℱ X hXa (fun z => σ (z.1,z.2.2))
    (hσ.comp (measurable_fst.prodMk measurable_snd.snd))
  have hLog : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T, x w t = x w t₀ + J w t -
      d.bracketDensityPrimitive
        (fun s z => (d.progressiveRealExtension hT.le (fun t w => k (t.val,X w t)) s z)^2) t w/2 := by
    filter_upwards [hEq] with w hw t
    have hh := (hw t).1
    change (X w t).1 = (X w t₀).1 + planarPathCoefficientIntegral
      (fun z => -(k z)^2/2) d.T hT.le t.val (X w) + J w t at hh
    rw [log_price_primitive_eq_clock (hT := hT) X k t w] at hh
    change (X w t).1 = (X w t₀).1 + J w t - _/2
    linarith
  let S (w : Ω₀) : C(Icc (0 : ℝ) d.T,ℝ) :=
    ⟨fun t => Real.exp (x w t)-Real.exp (x w t₀),
      (Real.continuous_exp.comp (x w).continuous).sub continuous_const⟩
  have hS := hJ.exponential_price (hT := hT) hA (fun w => (A w).continuous) hprog x
    (fun t => (hXa t).fst) hLog
  have hYeq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      Real.exp (X w t).1 = Real.exp (X w t₀).1 + S w t ∧
      (X w t).2 = (X w t₀).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t := by
    filter_upwards [hEq] with w hw t
    refine ⟨?_,(hw t).2⟩
    change Real.exp (X w t).1 = Real.exp (X w t₀).1 + (Real.exp (X w t).1-Real.exp (X w t₀).1)
    ring
  have hr' (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) : |ρ (t.val,z)| ≤ 1 :=
    (hρbound t.val t.2 z).trans hr₁.le
  have hS' : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => Real.exp (X w t).1 *
        Real.sqrt (d.a (t.val,(X w t).1)) * Real.sqrt (v (t.val,X w t)) *
        (Real.sqrt (M (t.val,(X w t).1)))⁻¹)) S := by
    have he : (fun (t : Icc (0 : ℝ) d.T) w => Real.exp (x w t)*k (t.val,X w t)) =
        fun t w => Real.exp (X w t).1 * Real.sqrt (d.a (t.val,(X w t).1)) *
          Real.sqrt (v (t.val,X w t)) * (Real.sqrt (M (t.val,(X w t).1)))⁻¹ := by
      funext t w
      change Real.exp (X w t).1 * k (t.val,X w t) = _
      simp only [k,calibratedLogPriceVolatility,mul_assoc]
    rw [← he]
    exact hS
  have hRot := arbitrary_exponential_factor_first_rotation (hT := hT) μ ℱc X hXc A B
    hA.relativeCompleted hB.relativeCompleted d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ r hr hr₁
    hρbound (martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hAB) S L hS'
    (hL.relativeCompleted (hT := hT) hB (fun w => (B w).continuous) hLprog) hYeq
  simp only [ℱc,relativeCompletedFiltration_idempotent] at hRot
  obtain ⟨W,hfirst,hWB,hWU,hpair,hExp,hLogTransfer⟩ := hRot
  have hLogW := hLogTransfer bₓ k hk ⟨J,hJ.relativeCompleted (hT := hT) hA
    (fun w => (A w).continuous) hprog,
    (hJ.pathwise_energy (hT := hT)).mono (fun w hw => by
      apply (hw.neg.div_const 2).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      simp only [bₓ,calibratedLogPriceDrift,progressiveRealExtension,Pi.neg_apply]
      rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2⟩]),
    hEq.mono (fun _ hw t => (hw t).1)⟩
  have hResult := proposition154_exponential (hT := hT) I hI M b σ v ρ hM hb hσ hv hρ
    r hr hr₁ hrBound hLocal D DD K hK hD hDD hDa hsec haCont hp hMixed μ ℱc X W
    (fun t => (hXc t).measurable) hPos hWB hWU (fun s t hst => (hpair s t hst).1)
    (fun s t hst => (hpair s t hst).2) hDrift Qprice hQprice hCal hMarg ν 𝒢 Z hZ hZ₀ hZw hZind
    hZinit hZlaw hZB hZU huniq hExp
  obtain ⟨hUnique,G,hG,hπ,hi,hpast,hReal,hLogReal⟩ := hResult
  constructor
  · intro Ω' _ μ' _ ℱ' B' U' hB' hU' hBc hUc hpair' X' Y'
      hXa' hYa' hX' hY' hinit' hpos' hMarg'
    let ℱ'' := relativeCompletedFiltration μ' ℱ'
    have hcomplete := relativeCompletedFiltration_idempotent μ' ℱ'
    have hXa'' : StronglyAdapted ℱ'' (fun t w => X' w t) :=
      fun t => (hXa' t).mono (le_relativeCompletedFiltration μ' ℱ' t)
    have hYa'' : StronglyAdapted ℱ'' (fun t w => Y' w t) :=
      fun t => (hYa' t).mono (le_relativeCompletedFiltration μ' ℱ' t)
    have hXX := hX'.relativeCompleted (hT := hT) hXa' hB' hU' hBc hUc hM hσ hv hρ
    have hYY := hY'.relativeCompleted (hT := hT) hYa' hB' hU' hBc hUc hM hσ hv hρ
    have hp (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
        let A := fun w => (B' t w-B' s w,U' t w-U' s w)
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (ℱ'' s) (MeasurableSpace.comap A inferInstance) μ' ∧
          HasLaw A ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ' :=
      ⟨indep_relativeAeSigma_left μ' _ _ (hpair' s t hst).1,(hpair' s t hst).2⟩
    have hBU := brownian_product_martingale_of_vector_increments μ' ℱ'' B' U'
      hB'.relativeCompleted hU'.relativeCompleted hp
    have hx := hXX.exponential (hT := hT) hcomplete X' hXa'' B' U'
      hB'.relativeCompleted hU'.relativeCompleted hBc hUc hBU M b σ v ρ hM hb hσ hv hρ
      (fun t w => hr' t (X' w t))
    have hy := hYY.exponential (hT := hT) hcomplete Y' hYa'' B' U'
      hB'.relativeCompleted hU'.relativeCompleted hBc hUc hBU M b σ v ρ hM hb hσ hv hρ
      (fun t w => hr' t (Y' w t))
    exact hUnique μ' ℱ'' hcomplete B' U' hB'.relativeCompleted hU'.relativeCompleted hBc hUc hp X' Y'
      hXa'' hYa'' hx hy hX'.2.1 hY'.2.1 hinit' hpos' hMarg'
  · refine ⟨W,hfirst,hWB,hWU,hpair,G,hG,hπ,hi,hpast,?_⟩
    have hbk : Measurable (fun z => k z*ρ z) := hk.mul hρ
    have huk : Measurable (fun z => k z*Real.sqrt (1-(ρ z)^2)) :=
      hk.mul ((measurable_const.sub (hρ.pow_const 2)).sqrt)
    refine ⟨hLogReal bₓ _ _ hbₓ hbk huk hLogW,?_,?_⟩
    · have hA' : HasLaw (fun w => (G (Z w),(Z w).2)) (μ.map (fun w => (X w,W w))) ν := hπ
      have hXm : Measurable X :=
        ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
      have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
        ((hWB.stronglyAdapted t).mono (ℱc.le t)).measurable.prodMk
          ((hWU.stronglyAdapted t).mono (ℱc.le t)).measurable)
      have hAQ : HasLaw (fun w => (X w,W w)) (μ.map (fun w => (X w,W w))) μ :=
        ⟨(hXm.prodMk hWm).aemeasurable,rfl⟩
      exact ((show d.HasIntegrableFactorDrift hT.le b μ X from hDrift).map
        (hT := hT) hb measurable_fst hAQ).pullback (hT := hT)
          (Z := fun w => (G (Z w),(Z w).2)) hA'
    · obtain ⟨_,_,L',_,_,hL',hE'⟩ := hReal
      exact ⟨L',hL',hE'.mono (fun _ hw t => (hw t).2)⟩

/-- A calibrated weak law given by its original correlated log-price SDE
admits a strong realization of (15.6) with the same joint law. For the fixed
conditional moment, pathwise uniqueness holds at the prescribed price curve.
The correlation bounds concern the open factor domain of the model. -/
theorem proposition154_of_scalar_equation
    (I : Set ℝ) (hI : IsOpen I)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hρbound : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → |ρ (t,(x,y))| ≤ r)
    (hLocal : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ I →
      ∃ V Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 d.T, ∀ x x' y, (x,y) ∈ K → (x',y) ∈ K →
        |Real.sqrt (v (t,(x,y)))| ≤ V ∧
        |Real.sqrt (v (t,(x,y))) - Real.sqrt (v (t,(x',y)))| ≤ Lv * |x-x'| ∧
        |ρ (t,(x,y)) - ρ (t,(x',y))| ≤ Lr * |x-x'|)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hDa : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (haCont : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hMixed : HasInverseRootMixedSobolev d.T (fun w => (Real.sqrt (M w))⁻¹) p)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (A B : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (J L : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility d.a M v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift d.a M v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
    (Qprice : ℝ → ProbabilityMeasure ℝ) (hQprice : Continuous Qprice)
    (hCal : HasScalarWeakEquationWithDrift Qprice d.a (fun z => -d.a z / 2) d.T)
    (hMarg : ∀ t ∈ Icc 0 d.T, (Qprice t : Measure ℝ) =
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1))
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZB : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let c := FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ
    d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c I →
    d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le M b σ v ρ I Qprice ∧
    ∃ W : Ω₀ → VectorPath d.T, (∀ w t, (W w t).1 = B w t) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t w => (W w t).1) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t w => (W w t).2) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (relativeCompletedFiltration μ ℱ s)
          (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
          HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
      let Q := μ.map (fun w => (X w,W w))
      ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
        let π := fun w => (G (Z w),(Z w).2)
        let 𝒢c := relativeCompletedFiltration ν 𝒢
        HasLaw π Q ν ∧ (jointFactorInput hT.le ∘ π) =ᵐ[ν] Z ∧
        (∀ t, Measurable[𝒢c t,relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t] π) ∧
        (∀ᵐ w ∂ν, ∀ t, (G (Z w) t).2 ∈ I) ∧
        d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ ν 𝒢c (G ∘ Z)
          (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro c huniq
  let ℱc := relativeCompletedFiltration μ ℱ
  let ρ' := fun z => clip r (ρ z)
  have hρ' : Measurable ρ' := (continuous_clip r).measurable.comp hρ
  have he (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) (hz : z.2 ∈ I) : ρ' (t.val,z) = ρ (t.val,z) :=
    clip_eq _ _ (hρbound t.val t.2 z.1 z.2 hz)
  have hglobal : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ' (t,z)| ≤ r :=
    fun t _ z => clip_abs_le _ _ hr
  have hLocal' : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ I →
      ∃ V Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 d.T, ∀ x x' y, (x,y) ∈ K → (x',y) ∈ K →
        |Real.sqrt (v (t,(x,y)))| ≤ V ∧
        |Real.sqrt (v (t,(x,y))) - Real.sqrt (v (t,(x',y)))| ≤ Lv * |x-x'| ∧
        |ρ' (t,(x,y)) - ρ' (t,(x',y))| ≤ Lr * |x-x'| := by
    intro K hK hKI
    obtain ⟨V,Lv,Lr,hV,hLv,hLr,hb⟩ := hLocal K hK hKI
    refine ⟨V,Lv,Lr,hV,hLv,hLr,?_⟩
    intro t ht x x' y hx hx'
    have hy : y ∈ I := (hKI hx).2
    rw [he ⟨t,ht⟩ (x,y) hy,he ⟨t,ht⟩ (x',y) hy]
    exact hb t ht x x' y hx hx'
  have heX : ∀ᵐ w ∂μ, ∀ t, ρ' (t.val,X w t) = ρ (t.val,X w t) :=
    hPos.mono (fun w hw t => he t (X w t) (hw t))
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (hX t).stronglyMeasurable
  have hXc (t) : Measurable[ℱc t] (fun w => X w t) :=
    (hX t).mono (le_relativeCompletedFiltration μ ℱ t) le_rfl
  let corr (θ : ℝ × (ℝ × ℝ) → ℝ) := d.progressiveRealExtension hT.le (fun t w => θ (t.val,X w t))
  let C (θ : ℝ × (ℝ × ℝ) → ℝ) := fun t w => A w t*B w t - d.bracketDensityPrimitive (corr θ) t w
  have heC (t : Icc (0 : ℝ) d.T) : C ρ t =ᵐ[μ] C ρ' t := by
    filter_upwards [heX] with w hw
    have hh : (corr ρ · w) = (corr ρ' · w) := by
      funext s
      exact (hw (scalarTimeClamp d.T hT.le s)).symm
    change A w t*B w t-(∫ s in Ioc 0 t.val,corr ρ s w) =
      A w t*B w t-(∫ s in Ioc 0 t.val,corr ρ' s w)
    rw [hh]
  have hCm (t : Icc (0 : ℝ) d.T) : Measurable (C ρ' t) := by
    have hm := d.progressiveRealExtension_measurable hT.le ℱ _
      (adapted_path_coefficient_progressive ℱ X hXa ρ' hρ')
    have hprod := ((hA.stronglyAdapted t).mono (ℱ.le t)).measurable.mul
      ((hB.stronglyAdapted t).mono (ℱ.le t)).measurable
    have hint := (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t.val))).measurable
    exact hprod.sub hint
  have hAB' : Martingale (C ρ') ℱc μ :=
    (martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hAB).congr
      (stronglyAdapted_relativeCompleted_of_ae μ ℱ (C ρ') hCm
        (fun t => (hAB.stronglyAdapted t).aestronglyMeasurable.congr (heC t))) heC
  have hk := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv
  have hJ' := hJ.relativeCompleted (hT := hT) hA (fun w => (A w).continuous)
    (adapted_path_coefficient_progressive ℱ X hXa _ hk)
  have hL' := hL.relativeCompleted (hT := hT) hB (fun w => (B w).continuous)
    (adapted_path_coefficient_progressive ℱ X hXa (fun z => σ (z.1,z.2.2))
      (hσ.comp (measurable_fst.prodMk measurable_snd.snd)))
  have ht := proposition154_of_global_correlation_bound (hT := hT) I hI M b σ v ρ' hM hb hσ hv hρ'
    r hr hr₁ hglobal hLocal' D DD K hK hD hDD hDa hsec haCont hp hMixed μ ℱc X hXc hPos
    A B hA.relativeCompleted hB.relativeCompleted hAB' J L hJ' hL' hEq hDrift Qprice hQprice hCal hMarg
    ν 𝒢 Z hZ hZ₀ hZw hZind hZinit hZlaw hZB hZU huniq
  simp only [ℱc,relativeCompletedFiltration_idempotent] at ht
  obtain ⟨hUnique,W,hfirst,hWB,hWU,hpair,G,hG,hπ,hi,hpast,hReal⟩ := ht
  constructor
  · intro Ω' _ μ' _ ℱ' B' U' hB' hU' hBc hUc hpair' X' Y'
      hXa' hYa' hX' hY' hinit' hpos' hMarg'
    let ℱ'' := relativeCompletedFiltration μ' ℱ'
    have hcomplete := relativeCompletedFiltration_idempotent μ' ℱ'
    have hXa'' : StronglyAdapted ℱ'' (fun t w => X' w t) :=
      fun t => (hXa' t).mono (le_relativeCompletedFiltration μ' ℱ' t)
    have hYa'' : StronglyAdapted ℱ'' (fun t w => Y' w t) :=
      fun t => (hYa' t).mono (le_relativeCompletedFiltration μ' ℱ' t)
    have hXX := (hX'.relativeCompleted (hT := hT) hXa' hB' hU' hBc hUc hM hσ hv hρ).congr_correlation
      (hT := hT) hcomplete hXa'' hM hv hρ'
      (hpos'.mono (fun w hw t => (he t (X' w t) (hw t).1).symm))
    have hYY := (hY'.relativeCompleted (hT := hT) hYa' hB' hU' hBc hUc hM hσ hv hρ).congr_correlation
      (hT := hT) hcomplete hYa'' hM hv hρ'
      (hpos'.mono (fun w hw t => (he t (Y' w t) (hw t).2).symm))
    have hp (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
        let A := fun w => (B' t w-B' s w,U' t w-U' s w)
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (ℱ'' s) (MeasurableSpace.comap A inferInstance) μ' ∧
          HasLaw A ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ' :=
      ⟨indep_relativeAeSigma_left μ' _ _ (hpair' s t hst).1,(hpair' s t hst).2⟩
    exact hUnique μ' ℱ'' B' U' hB'.relativeCompleted hU'.relativeCompleted hBc hUc hp
      X' Y' hXa'' hYa'' hXX hYY hinit' hpos' hMarg'
  · refine ⟨W,hfirst,hWB,hWU,hpair,G,hG,hπ,hi,hpast,?_⟩
    let Q := μ.map (fun w => (X w,W w))
    let 𝒢c := relativeCompletedFiltration ν 𝒢
    have hXm : Measurable X :=
      ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
    have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
      ((hWB.stronglyAdapted t).mono (ℱc.le t)).measurable.prodMk
        ((hWU.stronglyAdapted t).mono (ℱc.le t)).measurable)
    have hQpos := jointFactorPath_ae_stays_in μ X W hXm hWm I hI hPos
    rw [← hπ.map_eq] at hQpos
    have hP : ∀ᵐ w ∂ν, ∀ t, (G (Z w) t).2 ∈ I := ae_of_ae_map hπ.aemeasurable hQpos
    have hYa : StronglyAdapted 𝒢c (fun t w => G (Z w) t) := fun t =>
      (((jointFactor_state_eval_measurable t).mono
        (le_relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t) le_rfl).comp
          (hpast t)).stronglyMeasurable
    exact ⟨hP,hReal.congr_correlation (hT := hT) (relativeCompletedFiltration_idempotent ν 𝒢)
      hYa hM hv hρ (hP.mono (fun w hw t => he t (G (Z w) t) (hw t)))⟩

/-- Proposition 15.4 for an arbitrary continuous calibrated weak law.
The prescribed scalar curve is the actual log-price marginal, and its
weak equation follows from the conditional-moment identity on this basis. -/
theorem _root_.DufetelleMath.MathematicalFinance.calibrated_strong_log_realization
    (I : Set ℝ) (hI : IsOpen I)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hρbound : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → |ρ (t,(x,y))| ≤ r)
    (hLocal : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ I →
      ∃ V Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 d.T, ∀ x x' y, (x,y) ∈ K → (x',y) ∈ K →
        |Real.sqrt (v (t,(x,y)))| ≤ V ∧
        |Real.sqrt (v (t,(x,y))) - Real.sqrt (v (t,(x',y)))| ≤ Lv * |x-x'| ∧
        |ρ (t,(x,y)) - ρ (t,(x',y))| ≤ Lr * |x-x'|)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hDa : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (haCont : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hMixed : HasInverseRootMixedSobolev d.T (fun w => (Real.sqrt (M w))⁻¹) p)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (A B : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (J L : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility d.a M v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift d.a M v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
    (hV : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → 0 < v (t,(x,y)))
    (hCal : HasConditionalPriceCalibration hT.le μ X M v)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZB : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let c := FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ
    d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c I →
    d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le M b σ v ρ I (logPriceMarginal hT.le μ X) ∧
    ∃ W : Ω₀ → VectorPath d.T, (∀ w t, (W w t).1 = B w t) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t w => (W w t).1) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t w => (W w t).2) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (relativeCompletedFiltration μ ℱ s)
          (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
          HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
      let Q := μ.map (fun w => (X w,W w))
      ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
        let π := fun w => (G (Z w),(Z w).2)
        let 𝒢c := relativeCompletedFiltration ν 𝒢
        HasLaw π Q ν ∧ (jointFactorInput hT.le ∘ π) =ᵐ[ν] Z ∧
        (∀ t, Measurable[𝒢c t,relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t] π) ∧
        (∀ᵐ w ∂ν, ∀ t, (G (Z w) t).2 ∈ I) ∧
        d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ ν 𝒢c (G ∘ Z)
          (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  obtain ⟨hQ,hMarg,hScalar⟩ := d.calibrated_log_price_marginal (hT := hT) μ ℱ X
    (fun t => (hX t).stronglyMeasurable) I hPos M v hM hv hV hCal A J hA hJ
    (hEq.mono (fun _ hw t => (hw t).1))
  exact d.proposition154_of_scalar_equation (hT := hT) I hI M b σ v ρ hM hb hσ hv hρ
    r hr hr₁ hρbound hLocal D DD K hK hD hDD hDa hsec haCont hp hMixed
    μ ℱ X hX hPos A B hA hB hAB J L hJ hL hEq hDrift (logPriceMarginal hT.le μ X)
    hQ hScalar (fun t _ => hMarg t) ν 𝒢 Z hZ hZ₀ hZw hZind hZinit hZlaw hZB hZU

end LSV.OriginalLSVCoefficientValues
