/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.TriangularStrongRealization
import LSV.StrongExistence.Proposition154Exact

/-! The triangular price comparison transports the original log-price
weak solution through the joint factor-first realization. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Both equations of (15.6) with specified Borel price coefficient (a),
on a basis carrying the two factor-first Brownian drivers. -/
def HasTriangularLogEquations (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (B U : Icc (0:ℝ) d.T → Ω → ℝ) : Prop :=
  d.HasFactorFirstLogPriceEquation hT (calibratedLogPriceDrift a M v)
    (fun z => calibratedLogPriceVolatility a M v z*ρ z)
    (fun z => calibratedLogPriceVolatility a M v z*Real.sqrt (1-(ρ z)^2)) μ ℱ X B U ∧
  d.HasIntegrableFactorDrift hT b μ X ∧
  ∃ L : Ω → C(Icc (0:ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
      (d.progressiveRealExtension hT (fun t w => σ (t.val,(X w t).2))) L ∧
    ∀ᵐ w ∂μ, ∀ t : Icc (0:ℝ) d.T, (X w t).2 = (X w ⟨0,le_rfl,hT⟩).2 +
      planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT t.val (X w) + L w t

set_option maxHeartbeats 4200000 in
/-- Strong realization of an arbitrary original correlated weak logarithmic
law under (15.4) and (15.5). -/
theorem proposition152_strong_realization
    (I : Set ℝ) (hI : IsOpen I) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hρbound : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ r)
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
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility a M v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a M v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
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
    let c := FactorFirstCoefficients.ofCalibrated a M b σ v ρ ha hM hb hσ hv hρ
    d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c I →
    TriangularLocalLogMomentH1 d.T M →
    TriangularLocalVarianceCoefficients d.T I a v →
    TriangularLocalCorrelationModulus d.T I ρ →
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
        d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c (G ∘ Z)
          (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
        d.HasTriangularLogEquations hT.le a M b σ v ρ ν 𝒢c (G ∘ Z)
          (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro c huniq hm hCoef hCorr
  have hPrice : TriangularPriceLocalHalfHolder d.T c I :=
    TriangularPriceLocalHalfHolder.of_log_moment c I a M v ρ
      (fun _ _ _ => rfl) hm hr hr₁ (fun t ht x y => hρbound t ht (x,y)) hCoef hCorr
  let ℱc := relativeCompletedFiltration μ ℱ
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let k := calibratedLogPriceVolatility a M v
  let bₓ := calibratedLogPriceDrift a M v
  have hk : Measurable k := calibratedLogPriceVolatility_measurable a M v ha hM hv
  have hbₓ : Measurable bₓ := (hk.pow_const 2).neg.div_const 2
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
  have hS' : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => Real.exp (X w t).1 *
        Real.sqrt (a (t.val,(X w t).1)) * Real.sqrt (v (t.val,X w t)) *
        (Real.sqrt (M (t.val,(X w t).1)))⁻¹)) S := by
    have he : (fun (t : Icc (0 : ℝ) d.T) w => Real.exp (x w t)*k (t.val,X w t)) =
        fun t w => Real.exp (X w t).1 * Real.sqrt (a (t.val,(X w t).1)) *
          Real.sqrt (v (t.val,X w t)) * (Real.sqrt (M (t.val,(X w t).1)))⁻¹ := by
      funext t w
      change Real.exp (X w t).1 * k (t.val,X w t) = _
      simp only [k,calibratedLogPriceVolatility,mul_assoc]
    rw [← he]
    exact hS
  have hRot := arbitrary_exponential_factor_first_rotation (hT := hT) μ ℱc X hXc A B
    hA.relativeCompleted hB.relativeCompleted a M b σ v ρ ha hM hb hσ hv hρ r hr hr₁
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
  obtain ⟨G,hG,hπ,hi,hpast,hReal⟩ :=
    HasSpecifiedFactorFirstEquations.strong_realization_of_half_holder_price (hT := hT)
      c μ ℱc X W (fun t => (hXc t).measurable) hWB hWU (fun s t hst => (hpair s t hst).1)
      (fun s t hst => (hpair s t hst).2) hExp hDrift I hI huniq hPrice
      (by
        have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
          (fun t => (hX t).mono (ℱ.le t) le_rfl)
        have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
          ((hWB.stronglyAdapted t).mono (ℱc.le t)).measurable.prodMk
            ((hWU.stronglyAdapted t).mono (ℱc.le t)).measurable)
        have ha : IsOpen {w : VectorPath d.T | ∀ t, (w t).2 ∈ I} := by
          simpa only [MapsTo,Set.mem_univ,true_implies,Set.mem_preimage] using
            (ContinuousMap.isOpen_setOfPred_mapsTo
              (K := (Set.univ : Set (Icc (0:ℝ) d.T))) isCompact_univ (hI.preimage continuous_snd))
        exact (ae_map_iff (hXm.prodMk hWm).aemeasurable (ha.measurableSet.preimage measurable_fst)).2 hPos)

      ν 𝒢 Z hZ hZ₀ hZw hZind hZinit hZlaw hZB hZU
  let Q := μ.map (fun w => (X w,W w))
  let Y := G ∘ Z
  let V := fun w => (Z w).2
  have hXm : Measurable X :=
    ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hWB.stronglyAdapted t).mono (ℱc.le t)).measurable.prodMk
      ((hWU.stronglyAdapted t).mono (ℱc.le t)).measurable)
  have hA' : HasLaw (fun w => (Y w,V w)) Q ν := hπ
  have hY (t : Icc (0:ℝ) d.T) :
      Measurable[relativeCompletedFiltration ν 𝒢 t] (fun w => Y w t) :=
    ((jointFactor_state_eval_measurable t).mono
      (le_relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t) le_rfl).comp (hpast t)
  have hident : IdentDistrib (fun w => (X w,W w)) (fun w => (Y w,V w)) μ ν :=
    ⟨(hXm.prodMk hWm).aemeasurable,hA'.aemeasurable,hA'.map_eq.symm⟩
  have hbk : Measurable (fun z => k z*ρ z) := hk.mul hρ
  have huk : Measurable (fun z => k z*Real.sqrt (1-(ρ z)^2)) :=
    hk.mul ((measurable_const.sub (hρ.pow_const 2)).sqrt)
  have hnew := HasFactorFirstLogPriceEquation.transport (hT := hT) bₓ _ _ hbₓ hbk huk μ ν
    ℱc (relativeCompletedFiltration ν 𝒢) X W Y V (fun t => (hXc t).measurable) hY
    hWB hWU hZB.relativeCompleted hZU.relativeCompleted (fun s t hst => (hpair s t hst).1) hident hLogW
  rw [relativeCompletedFiltration_idempotent] at hnew
  have hAQ : HasLaw (fun w => (X w,W w)) Q μ := ⟨(hXm.prodMk hWm).aemeasurable,rfl⟩
  have hd : d.HasIntegrableFactorDrift hT.le b ν Y :=
    ((show d.HasIntegrableFactorDrift hT.le b μ X from hDrift).map
      (hT := hT) hb measurable_fst hAQ).pullback (hT := hT) (Z := fun w => (Y w,V w)) hA'
  have hFactor := hReal
  obtain ⟨_,_,L',_,_,hL',hE'⟩ := hFactor
  exact ⟨W,hfirst,hWB,hWU,hpair,G,hG,hπ,hi,hpast,hReal,hnew,hd,L',hL',hE'.mono (fun _ hw t => (hw t).2)⟩

set_option maxHeartbeats 2600000 in
/-- Pathwise uniqueness for the log-price and autonomous factor in
Proposition 15.2, using (15.4) and (15.5) from the initial time. -/
theorem proposition152_pathwise_uniqueness
    (I : Set ℝ) (hI : IsOpen I) (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) (hρb : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)|≤r)
    (hm : TriangularLocalLogMomentH1 d.T M)
    (hCoef : TriangularLocalVarianceCoefficients d.T I a v)
    (hCorr : TriangularLocalCorrelationModulus d.T I ρ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (B U : Icc (0:ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hPair : ∀ (s t : Icc (0:ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => (B t w-B s w,U t w-U s w)) inferInstance) μ ∧
        HasLaw (fun w => (B t w-B s w,U t w-U s w)) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t w => X w t)) (hYa : StronglyAdapted ℱ (fun t w => Y w t))
    (hX : d.HasTriangularLogEquations hT.le a M b σ v ρ μ ℱ X B U)
    (hY : d.HasTriangularLogEquations hT.le a M b σ v ρ μ ℱ Y B U)
    (hinit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩=Y w ⟨0,le_rfl,hT.le⟩)
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I ∧ (Y w t).2 ∈ I) :
    let c := FactorFirstCoefficients.ofCalibrated a M b σ v ρ ha hM hb hσ hv hρ
    d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c I → X =ᵐ[μ] Y := by
  intro c huniq
  let ℱc := relativeCompletedFiltration μ ℱ
  have hcomplete : relativeCompletedFiltration μ ℱc=ℱc :=
    relativeCompletedFiltration_idempotent μ ℱ
  have hp (s t : Icc (0:ℝ) d.T) (hst : s ≤ t) :
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱc s) (MeasurableSpace.comap (fun w => (B t w-B s w,U t w-U s w)) inferInstance) μ ∧
        HasLaw (fun w => (B t w-B s w,U t w-U s w)) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ :=
    ⟨indep_relativeAeSigma_left μ _ _ (hPair s t hst).1,(hPair s t hst).2⟩
  have hBU := brownian_product_martingale_of_vector_increments μ ℱc B U
    hB.relativeCompleted hU.relativeCompleted hp
  let k := calibratedLogPriceVolatility a M v
  have hk : Measurable k := calibratedLogPriceVolatility_measurable a M v ha hM hv
  have hpB : Measurable (fun z => k z*ρ z) := hk.mul hρ
  have hpU : Measurable (fun z => k z*Real.sqrt (1-(ρ z)^2)) :=
    hk.mul ((measurable_const.sub (hρ.pow_const 2)).sqrt)
  have ex (X : Ω → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
      (hX : d.HasTriangularLogEquations hT.le a M b σ v ρ μ ℱ X B U) :
      d.HasSpecifiedFactorFirstEquations hT.le c μ ℱc X B U := by
    obtain ⟨⟨J,K,hJ,hK,hDrift,hEq⟩,_,L,hL,hYL⟩ := hX
    have hXa' : StronglyAdapted ℱc (fun t w => X w t) :=
      fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t)
    have hLog : d.HasFactorFirstLogPriceEquation hT.le (fun z => -(k z)^2/2)
        (fun z => k z*ρ z) (fun z => k z*Real.sqrt (1-(ρ z)^2)) μ ℱc X B U :=
      ⟨J,K,hJ.relativeCompleted (hT := hT) hB hBc (adapted_path_coefficient_progressive ℱ X hXa _ hpB),
        hK.relativeCompleted (hT := hT) hU hUc (adapted_path_coefficient_progressive ℱ X hXa _ hpU),
        hDrift,hEq⟩
    obtain ⟨P,Q,hP,hQ,hE⟩ := hLog.exponential_price (hT := hT) hcomplete X hXa' B U
      hB.relativeCompleted hU.relativeCompleted hBc hUc hBU k ρ hk hρ
      (fun t w => (hρb t.val t.2 (X w t)).trans hr₁.le)
    have hL' := hL.relativeCompleted (hT := hT) hB hBc
      (adapted_path_coefficient_progressive ℱ X hXa (fun z => σ (z.1,z.2.2))
        (hσ.comp (measurable_fst.prodMk measurable_snd.snd)))
    have eB (t : Icc (0:ℝ) d.T) (w : Ω) : c.priceB (t.val,X w t)=
        (Real.exp (X w t).1*k (t.val,X w t))*ρ (t.val,X w t) := by
      simp only [c,FactorFirstCoefficients.ofCalibrated,factorFirstPricePrefactor,factorFirstCorrelation,
        Prod.smul_fst,smul_eq_mul,k,calibratedLogPriceVolatility]
      ring
    have eU (t : Icc (0:ℝ) d.T) (w : Ω) : c.priceU (t.val,X w t)=
        (Real.exp (X w t).1*k (t.val,X w t))*Real.sqrt (1-(ρ (t.val,X w t))^2) := by
      simp only [c,FactorFirstCoefficients.ofCalibrated,factorFirstPricePrefactor,factorFirstCorrelation,
        Prod.smul_snd,smul_eq_mul,k,calibratedLogPriceVolatility]
      ring
    exact ⟨P,Q,L,by simpa only [eB] using hP,by simpa only [eU] using hQ,hL',
      (hE.and hYL).mono (fun _ hw t => ⟨hw.1 t,hw.2 t⟩)⟩
  have hPrice : TriangularPriceLocalHalfHolder d.T c I :=
    TriangularPriceLocalHalfHolder.of_log_moment c I a M v ρ
      (fun _ _ _ => rfl) hm hr hr₁ (fun t ht x y => hρb t ht (x,y)) hCoef hCorr
  exact specified_factor_first_pathwise_unique_of_half_holder_price (hT := hT) I hI huniq hPrice μ ℱc hcomplete X Y
    (fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t))
    (fun t => (hYa t).mono (le_relativeCompletedFiltration μ ℱ t))
    B U hB.relativeCompleted hU.relativeCompleted hBc hUc hBU (ex X hXa hX) (ex Y hYa hY) hX.2.1 hY.2.1 hinit hPos

end LSV.OriginalLSVCoefficientValues
