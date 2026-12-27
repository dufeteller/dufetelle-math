/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition154Exact

/-! Uniqueness of the joint state path law at a fixed conditional moment and price curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {I : Set ℝ} {M b σ : ℝ × ℝ → ℝ} {v ρ : ℝ × (ℝ × ℝ) → ℝ}

/-- The original correlated weak equations of Proposition 15.4 on a given basis,
with the coefficient evaluated at the specified function `M`. Calibration is
separate, so a competing solution need only solve this fixed equation. -/
structure FixedMomentWeakSolution {Ω : Type*} [MeasurableSpace Ω]
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T) (I : Set ℝ)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (μ : Measure Ω) (X : Ω → VectorPath d.T) where
  filtration : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)
  adapted : ∀ t, Measurable[filtration t] (fun w => X w t)
  stays : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I
  A : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  B : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  J : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  L : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  brownianA : FiniteHorizonBrownian d.T hT μ filtration (fun t w => A w t)
  brownianB : FiniteHorizonBrownian d.T hT μ filtration (fun t w => B w t)
  cross : Martingale (fun t w => A w t * B w t - d.bracketDensityPrimitive
    (d.progressiveRealExtension hT (fun s z => ρ (s.val, X z s))) t w) filtration μ
  priceIntegral : d.IsContinuousLocalUnitClockItoIntegral hT μ filtration (fun t w => A w t)
    (d.progressiveRealExtension hT (fun t w => calibratedLogPriceVolatility d.a M v (t.val, X w t))) J
  factorIntegral : d.IsContinuousLocalUnitClockItoIntegral hT μ filtration (fun t w => B w t)
    (d.progressiveRealExtension hT (fun t w => σ (t.val, (X w t).2))) L
  equations : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
    (X w t).1 = (X w ⟨0, le_rfl, hT⟩).1 + planarPathCoefficientIntegral
      (calibratedLogPriceDrift d.a M v) d.T hT t.val (X w) + J w t ∧
    (X w t).2 = (X w ⟨0, le_rfl, hT⟩).2 +
      planarPathCoefficientIntegral (fun z => b (z.1, z.2.2)) d.T hT t.val (X w) + L w t
  drift : d.HasIntegrableFactorDrift hT b μ X

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → VectorPath d.T}

/-- Construct a common, small canonical input space even when the original
probability spaces are in different universes. Only the initial state and the
rotated Brownian pair on this space will be used to realize the two laws. -/
private theorem FixedMomentWeakSolution.canonical_input
    (S : d.FixedMomentWeakSolution hT.le I M b σ v ρ μ X)
    (hρ : Measurable ρ) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hbound : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → |ρ (t,(x,y))| ≤ r) :
    ∃ Q : ProbabilityMeasure (JointFactorPaths d.T),
      IdentDistrib (fun w => X w ⟨0, le_rfl, hT.le⟩)
        (fun z : JointFactorPaths d.T => z.1 ⟨0, le_rfl, hT.le⟩) μ Q ∧
      FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T)
        (fun t (z : JointFactorPaths d.T) => (z.2 t).1) ∧
      FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T)
        (fun t (z : JointFactorPaths d.T) => (z.2 t).2) ∧
      ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let Δ := fun z : JointFactorPaths d.T => z.2 t - z.2 s
        let δ : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (jointFactorPathFiltration d.T s) (MeasurableSpace.comap Δ inferInstance) Q ∧
          HasLaw Δ ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) Q := by
  let ℱ := S.filtration
  let ℱc := relativeCompletedFiltration μ ℱ
  let corr (t : Icc (0 : ℝ) d.T) (w : Ω) := clip r (ρ (t.val, X w t))
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (S.adapted t).stronglyMeasurable
  have hc : IsStronglyProgressive ℱ corr :=
    adapted_path_coefficient_progressive ℱ X hXa _ ((continuous_clip r).measurable.comp hρ)
  let C := fun t w => S.A w t * S.B w t -
    d.bracketDensityPrimitive (d.progressiveRealExtension hT.le corr) t w
  have he (t : Icc (0 : ℝ) d.T) : (fun w => S.A w t * S.B w t -
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le (fun u z => ρ (u.val,X z u))) t w)
      =ᵐ[μ] C t := by
    filter_upwards [S.stays] with w hw
    have hh : (fun s => d.progressiveRealExtension hT.le corr s w) =
        (fun s => d.progressiveRealExtension hT.le (fun u z => ρ (u.val,X z u)) s w) := by
      funext s
      let u := scalarTimeClamp d.T hT.le s
      exact clip_eq _ _ (hbound u.val u.2 _ _ (hw u))
    exact congrArg (fun f : ℝ → ℝ => S.A w t * S.B w t - ∫ s in Ioc 0 t.val, f s) hh.symm
  have hm (t : Icc (0 : ℝ) d.T) : Measurable (C t) :=
    (((S.brownianA.stronglyAdapted t).mono (ℱ.le t)).measurable.mul
      ((S.brownianB.stronglyAdapted t).mono (ℱ.le t)).measurable).sub
      (((d.progressiveRealExtension_measurable hT.le ℱ _ hc).stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ioc 0 t.val))).measurable)
  have hC : Martingale C ℱc μ := (martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ S.cross).congr
    (stronglyAdapted_relativeCompleted_of_ae μ ℱ C hm
      (fun t => (S.cross.stronglyAdapted t).aestronglyMeasurable.congr (he t))) he
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  have hXc (t) := (S.adapted t).mono (le_relativeCompletedFiltration μ ℱ t) le_rfl
  obtain ⟨J,K,_,_,_,_,hU,_,_,hpair⟩ := d.exists_factor_first_rotation hT μ ℱc
    (fun t w => S.A w t) (fun t w => S.B w t) corr S.brownianA.relativeCompleted
    S.brownianB.relativeCompleted (fun w => (S.A w).continuous) (fun w => (S.B w).continuous)
    (adapted_path_coefficient_progressive ℱc X (fun t => (hXc t).stronglyMeasurable) _
      ((continuous_clip r).measurable.comp hρ)) r hr hr₁ (fun _ _ => clip_abs_le _ _ hr) hC
    (relativeCompletedFiltration_idempotent μ ℱ)
  let W (w : Ω) : VectorPath d.T := (S.B w).prodMk (J w + K w)
  have hW (t) : Measurable[ℱc t] (fun w => W w t) :=
    (S.brownianB.relativeCompleted.stronglyAdapted t).measurable.prodMk (hU.stronglyAdapted t).measurable
  let F (w : Ω) : JointFactorPaths d.T := (X w, W w)
  have hF : Measurable F := (ContinuousMap.measurable_iff_eval.2
    (fun t => (S.adapted t).mono (ℱ.le t) le_rfl)).prodMk
    (ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱc.le t) le_rfl))
  let Q := μ.map F
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  obtain ⟨hB,hU',hi⟩ := jointFactorPath_brownian hT.le μ ℱc X W hXc hW
    S.brownianB.relativeCompleted hU (fun s t hst => (hpair s t hst).1)

  have eval₀ : Measurable (fun z : JointFactorPaths d.T => z.1 ⟨0, le_rfl, hT.le⟩) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst
  refine ⟨⟨Q,hQ⟩, ⟨(eval₀.comp hF).aemeasurable, eval₀.aemeasurable, (Measure.map_map eval₀ hF).symm⟩,
    hB, hU', ?_⟩
  intro s t hst Δ δ
  have hmΔ : Measurable Δ := ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval s).comp measurable_snd)
  exact ⟨hi s t hst, ⟨hmΔ.aemeasurable, (Measure.map_map hmΔ hF).trans (hpair s t hst).2.map_eq⟩⟩

variable (hI : IsOpen I)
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
    (huniq : d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le
      (FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ) I)

include hI hr hr₁ hρbound hLocal hK hD hDD hDa hsec haCont hp hMixed huniq

/-- Realize a weak law on prescribed inputs by Proposition 15.4 and project the
joint state and noise law to the state paths. -/
private theorem realize_fixed_moment_at_curve
    (S : d.FixedMomentWeakSolution hT.le I M b σ v ρ μ X)
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (hScalar : HasScalarWeakEquationWithDrift q d.a (fun z => -d.a z / 2) d.T)
    (hMarg : ∀ t ∈ Icc 0 d.T, (q t : Measure ℝ) =
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1))
    {E : Type} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace E))
    (Z : E → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0, le_rfl, hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) Q)
    (hinit : IdentDistrib (fun w => X w ⟨0, le_rfl, hT.le⟩) (fun w => (Z w).1) μ Q)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t - (Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) Q)
    (hB : FiniteHorizonBrownian d.T hT.le Q 𝒢 (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le Q 𝒢 (fun t w => ((Z w).2 t).2)) :
    let ℱc := relativeCompletedFiltration Q 𝒢
    d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le M b σ v ρ I q ∧
    ∃ Y : E → VectorPath d.T, IdentDistrib X Y μ Q ∧
      StronglyAdapted ℱc (fun t w => Y w t) ∧
      (∀ᵐ w ∂Q, Y w ⟨0, le_rfl, hT.le⟩ = (Z w).1) ∧
      (∀ᵐ w ∂Q, ∀ t, (Y w t).2 ∈ I) ∧
      d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ Q ℱc Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro ℱc
  obtain ⟨hu,W,_,hWB,hWU,_,G,_,hπ,hi,hpast,hpos,hEq⟩ :=
    d.proposition154_of_scalar_equation (hT := hT) I hI M b σ v ρ hM hb hσ hv hρ
      r hr hr₁ hρbound hLocal D DD K hK hD hDD hDa hsec haCont hp hMixed
      μ S.filtration X S.adapted S.stays S.A S.B S.brownianA S.brownianB S.cross
      S.J S.L S.priceIntegral S.factorIntegral S.equations S.drift q hq hScalar hMarg
      Q 𝒢 Z hZ hZ₀ hZw hind hinit hlaw hB hU huniq
  let F (w : Ω) : JointFactorPaths d.T := (X w, W w)
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun t => (S.adapted t).mono (S.filtration.le t) le_rfl)
  let ℱ := relativeCompletedFiltration μ S.filtration
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hWB.stronglyAdapted t).mono (ℱ.le t)).measurable.prodMk
      ((hWU.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hF : HasLaw F (μ.map F) μ := hasLaw_map (hXm.prodMk hWm).aemeasurable
  refine ⟨hu, G ∘ Z, (hF.identDistrib hπ).comp measurable_fst, ?_, ?_, hpos, hEq⟩
  · exact fun t => (((jointFactor_state_eval_measurable t).mono
      (le_relativeCompletedFiltration (μ.map F) (jointFactorPathFiltration d.T) t) le_rfl).comp
        (hpast t)).stronglyMeasurable
  · exact hi.mono (fun _ hw => congrArg Prod.fst hw)

/-- Compare the two realizations on any common Brownian input basis. -/
private theorem fixed_moment_law_eq_on_input
    (S : d.FixedMomentWeakSolution hT.le I M b σ v ρ μ X)
    (hV : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → 0 < v (t,(x,y)))
    (hCal : HasConditionalPriceCalibration hT.le μ X M v)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : Ω' → VectorPath d.T} (S' : d.FixedMomentWeakSolution hT.le I M b σ v ρ ν Y)
    (hinit : IdentDistrib (fun w => X w ⟨0, le_rfl, hT.le⟩)
      (fun w => Y w ⟨0, le_rfl, hT.le⟩) μ ν)
    (q : ℝ → ProbabilityMeasure ℝ)
    (hXq : logPriceMarginal hT.le μ X =ᵐ[volume.restrict (Ioc 0 d.T)] q)
    (hYq : logPriceMarginal hT.le ν Y =ᵐ[volume.restrict (Ioc 0 d.T)] q)
    {E : Type} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace E))
    (Z : E → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0, le_rfl, hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) Q)
    (hTargetInit : IdentDistrib (fun w => X w ⟨0, le_rfl, hT.le⟩) (fun w => (Z w).1) μ Q)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t - (Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) Q)
    (hB : FiniteHorizonBrownian d.T hT.le Q 𝒢 (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le Q 𝒢 (fun t w => ((Z w).2 t).2)) :
    IdentDistrib X Y μ ν := by
  let qX := logPriceMarginal hT.le μ X
  obtain ⟨hqX, hmX, hScalar⟩ := d.calibrated_log_price_marginal (hT := hT) μ S.filtration X
    (fun t => (S.adapted t).stronglyMeasurable) I S.stays M v hM hv hV hCal S.A S.J
    S.brownianA S.priceIntegral (S.equations.mono (fun _ hw t => (hw t).1))
  have hYm : Measurable (fun w => ContinuousMap.fst.comp (Y w)) :=
    ContinuousMap.measurable_iff_eval.2 (fun t => ((S'.adapted t).mono (S'.filtration.le t) le_rfl).fst)
  have hsame := hXq.trans hYq.symm
  rw [restrict_Ioc_eq_restrict_Icc] at hsame
  have hcurves := Measure.eqOn_Icc_of_ae_eq volume hT.ne hsame hqX.continuousOn
    (scalarProcessMarginal_continuous ν hT.le hYm).continuousOn
  have hmY (t : ℝ) (ht : t ∈ Icc 0 d.T) : (qX t : Measure ℝ) =
      ν.map (fun w => (Y w (scalarTimeClamp d.T hT.le t)).1) :=
    (congrArg ProbabilityMeasure.toMeasure (hcurves ht)).trans (scalarProcessMarginal_toMeasure ν hT.le hYm t)
  obtain ⟨hu, X', hXX, haX, hiX, hpX, heX⟩ := realize_fixed_moment_at_curve (hT := hT)
    hI hM hb hσ hv hρ r hr hr₁ hρbound hLocal D DD K hK hD hDD hDa hsec haCont hp hMixed huniq
    S qX hqX hScalar (fun t _ => hmX t) Q 𝒢 Z hZ hZ₀ hZw hind hTargetInit hlaw hB hU
  obtain ⟨_, Y', hYY, haY, hiY, hpY, heY⟩ := realize_fixed_moment_at_curve (hT := hT)
    hI hM hb hσ hv hρ r hr hr₁ hρbound hLocal D DD K hK hD hDD hDa hsec haCont hp hMixed huniq
    S' qX hqX hScalar hmY Q 𝒢 Z hZ hZ₀ hZw hind (hinit.symm.trans hTargetInit) hlaw hB hU
  let ℱc := relativeCompletedFiltration Q 𝒢
  have hXY : X' =ᵐ[Q] Y' := by
    have hpairc (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
        let Δ := fun w : E => (((Z w).2 t).1 - ((Z w).2 s).1, ((Z w).2 t).2 - ((Z w).2 s).2)
        let δ : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱc s) (MeasurableSpace.comap Δ inferInstance) Q ∧
          HasLaw Δ ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) Q := by
      exact ⟨indep_relativeAeSigma_left Q (𝒢 s) _ (hind s t hst), hlaw s t hst⟩
    apply hu Q ℱc (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) hB.relativeCompleted hU.relativeCompleted
      (fun w => continuous_fst.comp (Z w).2.continuous) (fun w => continuous_snd.comp (Z w).2.continuous)
      hpairc X' Y' haX haY heX heY
    · filter_upwards [hiX, hiY] with z hx hy using hx.trans hy.symm
    · filter_upwards [hpX, hpY] with z hx hy t using ⟨hx t, hy t⟩
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      have ev : Measurable (fun u : VectorPath d.T => (u (scalarTimeClamp d.T hT.le t)).1) :=
        (ContinuousMap.measurable_eval _).fst
      exact ⟨(hXX.comp ev).map_eq.symm.trans (hmX t).symm,
        (hYY.comp ev).map_eq.symm.trans (hmY t ⟨ht.1.le, ht.2⟩).symm⟩
  exact (hXX.trans (IdentDistrib.of_ae_eq hXX.aemeasurable_snd hXY)).trans hYY.symm

/-- Uniqueness of the joint (log-price, factor) path law for the frozen
coefficient of a calibrated weak solution of Proposition 15.4. The laws
may live on different bases. The common initial law is joint and arbitrary.
The prescribed log-price curve is required only almost everywhere in time. -/
theorem fixed_moment_weak_uniqueness_at_price_curve
    (S : d.FixedMomentWeakSolution hT.le I M b σ v ρ μ X)
    (hV : ∀ t ∈ Icc 0 d.T, ∀ x y, y ∈ I → 0 < v (t,(x,y)))
    (hCal : HasConditionalPriceCalibration hT.le μ X M v)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : Ω' → VectorPath d.T} (S' : d.FixedMomentWeakSolution hT.le I M b σ v ρ ν Y)
    (hinit : IdentDistrib (fun w => X w ⟨0, le_rfl, hT.le⟩)
      (fun w => Y w ⟨0, le_rfl, hT.le⟩) μ ν)
    (q : ℝ → ProbabilityMeasure ℝ)
    (hXq : logPriceMarginal hT.le μ X =ᵐ[volume.restrict (Ioc 0 d.T)] q)
    (hYq : logPriceMarginal hT.le ν Y =ᵐ[volume.restrict (Ioc 0 d.T)] q) :
    IdentDistrib X Y μ ν := by
  obtain ⟨Q,hi,hB,hU,hpair⟩ := S.canonical_input (hT := hT) hρ r hr hr₁ hρbound
  let Z (z : JointFactorPaths d.T) := (z.1 ⟨0, le_rfl, hT.le⟩, z.2)
  have hind (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) := (hpair s t hst).1
  have hlaw (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) := (hpair s t hst).2
  have hZm : Measurable Z := measurable_jointFactorInput hT.le
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  have hZ₀ : Measurable[jointFactorPathFiltration d.T t₀] (fun z => (Z z).1) :=
    jointFactor_state_eval_measurable (T := d.T) t₀
  have hZw (t : Icc (0 : ℝ) d.T) :
      Measurable[jointFactorPathFiltration d.T t] (fun z => (Z z).2 t) :=
    jointFactor_noise_eval_measurable (T := d.T) t
  exact fixed_moment_law_eq_on_input (hT := hT) (E := JointFactorPaths d.T)
    hI hM hb hσ hv hρ r hr hr₁ hρbound hLocal D DD K hK hD hDD hDa hsec haCont hp hMixed huniq
    S hV hCal S' hinit q hXq hYq (Q : Measure (JointFactorPaths d.T)) (jointFactorPathFiltration d.T)
    Z hZm hZ₀ hZw hind hi hlaw hB hU

end LSV.OriginalLSVCoefficientValues
