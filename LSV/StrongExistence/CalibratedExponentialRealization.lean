/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstRealization
import LSV.StrongExistence.JointLogPriceTransport
import LSV.StrongExistence.SpecifiedScalarPriceDensity
import LSV.StrongExistence.OpenFactorPriceCoefficients
import LSV.StrongExistence.ScalarMaximumForwardComparison

/-! Proposition 15.4 for an arbitrary weak basis in exponential-price coordinates. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- The two mixed Sobolev estimates in (15.10), using the absolutely
continuous representative of each one-dimensional Sobolev section. -/
def HasInverseRootMixedSobolev (T : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ (R s t : ℝ), 0 < R → 0 < s → s ≤ t → t ≤ T →
    let J := Icc (-R - 1) (R + 1)
    let J' := Ioc (-R - 1) (R + 1)
    let ν := volume.restrict (Ioc s t)
    ∃ (C : ℝ≥0∞) (G D : ℝ × ℝ → ℝ), C ≠ ⊤ ∧ Measurable G ∧ Measurable D ∧
      (∀ᵐ u ∂ν, ∀ᵐ x ∂volume.restrict J, G (u,x) = F (u,x)) ∧
      (∀ᵐ u ∂ν, AbsolutelyContinuousOnInterval (fun x => G (u,x)) (-R - 1) (R + 1) ∧
        (fun x => D (u,x)) =ᵐ[volume.restrict J'] deriv (fun x => G (u,x))) ∧
      (∀ᵐ u ∂ν, (∫⁻ x in J', ENNReal.ofReal |G (u,x)| ^ p) ≤ C) ∧
      (∫⁻ u, (∫⁻ x in J', ENNReal.ofReal |D (u,x)| ^ p) ^ (2 / p) ∂ν) ≠ ⊤

/-- The drift-free exponential price coefficients of (15.6). -/
noncomputable def FactorFirstCoefficients.ofCalibrated
    (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ) : FactorFirstCoefficients where
  priceB w := ((Real.sqrt (M (w.1,w.2.1)))⁻¹ •
    factorFirstPricePrefactor w.2.1 (a (w.1,w.2.1)) (Real.sqrt (v w)) (ρ w)).1
  priceU w := ((Real.sqrt (M (w.1,w.2.1)))⁻¹ •
    factorFirstPricePrefactor w.2.1 (a (w.1,w.2.1)) (Real.sqrt (v w)) (ρ w)).2
  factorDrift := b
  factorDiffusion := σ
  priceB_measurable := by unfold factorFirstPricePrefactor; fun_prop
  priceU_measurable := by unfold factorFirstPricePrefactor; fun_prop
  factorDrift_measurable := hb
  factorDiffusion_measurable := hσ

/-- Compact support in an open state domain carries to the joint path
law for a sample path that stays in the domain at every time. -/
theorem jointFactorPath_ae_stays_in
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω)
    (X W : Ω → VectorPath T) (hX : Measurable X) (hW : Measurable W)
    (I : Set ℝ) (hI : IsOpen I) (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I) :
    ∀ᵐ (z : JointFactorPaths T) ∂μ.map (fun w => (X w,W w)), ∀ t, (z.1 t).2 ∈ I := by
  have hm : MeasurableSet {z : JointFactorPaths T | ∀ t, (z.1 t).2 ∈ I} := by
    have hs : IsOpen {p : VectorPath T | MapsTo p univ (Prod.snd ⁻¹' I)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (hI.preimage continuous_snd)
    simpa only [preimage,MapsTo,mem_univ,true_implies,mem_ofPred_eq] using measurable_fst hs.measurableSet
  exact (ae_map_iff (hX.prodMk hW).aemeasurable hm).2 hPos

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Uniqueness with the calibrated coefficient held fixed, restricted to
solutions whose price marginals equal the prescribed scalar curve. -/
def FactorFirstPathwiseUniqueAtPriceCurve (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (c : FactorFirstCoefficients) (I : Set ℝ) (q : ℝ → ProbabilityMeasure ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)),
    relativeCompletedFiltration μ ℱ = ℱ →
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
        d.HasSpecifiedFactorFirstEquations hT c μ ℱ X B U →
        d.HasSpecifiedFactorFirstEquations hT c μ ℱ Y B U →
        d.HasIntegrableFactorDrift hT c.factorDrift μ X →
        d.HasIntegrableFactorDrift hT c.factorDrift μ Y →
        (∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT⟩ = Y w ⟨0,le_rfl,hT⟩) →
        (∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I ∧ (Y w t).2 ∈ I) →
        (∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
          μ.map (fun w => (X w (scalarTimeClamp d.T hT t)).1) = (q t : Measure ℝ) ∧
          μ.map (fun w => (Y w (scalarTimeClamp d.T hT t)).1) = (q t : Measure ℝ)) →
        X =ᵐ[μ] Y

/-- A prescribed calibrated weak solution on any basis in factor-first,
exponential-price coordinates has a strong realization of its full joint
path law. Its scalar forward identity supplies the bounded density on
positive strips. No bound on the conditional moment is assumed. -/
theorem proposition154_exponential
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
    (X W : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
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
    d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2) →
    let Q := μ.map (fun w => (X w,W w))
    d.FactorFirstPathwiseUniqueAtPriceCurve hT.le c I Qprice ∧
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := fun w => (G (Z w),(Z w).2)
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π Q ν ∧ (jointFactorInput hT.le ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t,relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t] π) ∧
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      ∀ b k l : ℝ × (ℝ × ℝ) → ℝ, Measurable b → Measurable k → Measurable l →
        d.HasFactorFirstLogPriceEquation hT.le b k l μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2) →
        d.HasFactorFirstLogPriceEquation hT.le b k l ν 𝒢c (G ∘ Z)
          (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro c huniq hEq Q
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hB.stronglyAdapted t).mono (ℱ.le t)).measurable.prodMk
      ((hU.stronglyAdapted t).mono (ℱ.le t)).measurable)
  let μp : ProbabilityMeasure Ω₀ := ⟨μ,inferInstance⟩
  have hInitM : Measurable (fun w => X w t₀) := (ContinuousMap.measurable_eval t₀).comp hXm
  let μ₀ := μp.map (fun w => X w t₀)
  have hinit : Qprice 0 = μ₀.map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    have hz : scalarTimeClamp d.T hT.le 0 = t₀ :=
      Subtype.ext (scalarTimeClamp_value d.T hT.le 0 t₀.2)
    calc
      (Qprice 0 : Measure ℝ) = μ.map (fun w => (X w t₀).1) := by
        simpa only [hz] using hMarg 0 t₀.2
      _ = (μ.map (fun w => X w t₀)).map Prod.fst := (Measure.map_map measurable_fst hInitM).symm
      _ = (μ₀.map Prod.fst : Measure ℝ) := rfl
  obtain ⟨q,hq,hqMarg,hUpper⟩ := d.specified_scalar_price_density hT Qprice hQprice hCal μ₀
    hinit D DD K hK hD hDD hDa hsec haCont
  have hqLaw : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 d.T))] with t ht
    exact (hMarg t ⟨ht.1.le,ht.2⟩).symm.trans (hqMarg t ht)
  let F := fun w : ℝ × ℝ => (Real.sqrt (M w))⁻¹
  have hF : Measurable F := hM.sqrt.inv
  have hSob : PriceInverseRootLocalSobolev d.T F q p := by
    apply PriceInverseRootLocalSobolev.of_mixed_estimates (zero_lt_one.trans hp) F q _ hMixed
    intro R s t hR hs hst ht
    obtain ⟨C,hC,hCb⟩ := hUpper s hs
    refine ⟨C,hC,?_⟩
    exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hCb).mono
      (fun _ hw => hw.filter_mono ae_restrict_le)
  obtain ⟨La,_,ha⟩ := original_scalar_spatial_lipschitz d.T d.amin d.amax K d.amin_pos d.amin_le_amax
    hK d.a D DD d.a_measurable hD hDD d.a_bounds hDa hsec haCont
  have hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      ∀ x y, |d.a (t,x)-d.a (t,y)| ≤ L*|x-y| := ⟨La,La.coe_nonneg,ha.mono (fun _ ht x y => by
        simpa only [Real.dist_eq] using ht.1.dist_le_mul x y)⟩
  let P := fun w : ℝ × (ℝ × ℝ) =>
    factorFirstPricePrefactor w.2.1 (d.a (w.1,w.2.1)) (Real.sqrt (v w)) (ρ w)
  have hCo := factorFirstPricePrefactor_open_factor_bounds d.T I d.a (fun w => Real.sqrt (v w))
    ρ d.amin_pos hr hr₁ d.a_bounds hρbound hI hLip hLocal
  constructor
  · intro Ω' _ μ' _ ℱ' hc B U hB' hU' hBc hUc hi X' Y' hXa hYa hX' hY' hDx' hDy' hinit' hpos' hMarg'
    have hBU := brownian_product_martingale_of_vector_increments μ' ℱ' B U hB' hU' hi
    have hqRep : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
        (Qprice t : Measure ℝ) = volume.withDensity (fun x => q (t,x)) :=
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 d.T))).mono
        (fun t ht => hqMarg t ht)
    exact specified_factor_first_pathwise_unique_with_integrable_drift (hT := hT) (c := c) I hI huniq F hF P
      (fun _ _ => rfl) q hq hp hCo hSob μ' ℱ' hc X' Y' hXa hYa B U hB' hU' hBc hUc hBU
      hX' hY' hDx' hDy' hinit' hpos'
      ((hMarg'.and hqRep).mono (fun _ h => h.1.1.trans h.2))
      ((hMarg'.and hqRep).mono (fun _ h => h.1.2.trans h.2))
  · obtain ⟨G,hG,hπ,he,ha,hStrong⟩ :=
      hEq.strong_realization (hT := hT) c μ ℱ X W hX hB hU hind hlaw hDrift I hI huniq F hF P
        (fun _ _ => rfl) q hq hqLaw hp hCo hSob (jointFactorPath_ae_stays_in μ X W hXm hWm I hI hPos)
        ν 𝒢 Z hZ hZ₀ hZw hZind hZinit hZlaw hZB hZU
    refine ⟨G,hG,hπ,he,ha,hStrong,?_⟩
    intro b' k l hb' hk hl hLog
    let 𝒢c := relativeCompletedFiltration ν 𝒢
    have hYa (t : Icc (0 : ℝ) d.T) : Measurable[𝒢c t] (fun w => G (Z w) t) :=
      ((jointFactor_state_eval_measurable t).mono
        (le_relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t) le_rfl).comp (ha t)
    have hSame : IdentDistrib (fun w => (X w,W w)) (fun w => (G (Z w),(Z w).2)) μ ν :=
      ⟨(hXm.prodMk hWm).aemeasurable,hπ.aemeasurable,hπ.map_eq.symm⟩
    have h := hLog.transport (hT := hT) b' k l hb' hk hl μ ν ℱ 𝒢c X W (G ∘ Z) (fun w => (Z w).2)
      hX hYa hB hU hZB.relativeCompleted hZU.relativeCompleted hind hSame
    simpa only [𝒢c,relativeCompletedFiltration_idempotent] using h

end OriginalLSVCoefficientValues
end LSV
