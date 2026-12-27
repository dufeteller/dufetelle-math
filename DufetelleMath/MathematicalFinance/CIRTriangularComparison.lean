/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.TriangularLogRealization

/-! Uniqueness of the joint path law for the correlated triangular log-price equation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

set_option autoImplicit false
set_option Elab.async false

namespace LSV.OriginalLSVCoefficientValues

/-- A weak solution with the original correlated Brownian motions. The coefficients
are prescribed functions. No marginal curve or calibration identity is required. -/
structure TriangularCorrelatedSolution {Ω : Type*} [MeasurableSpace Ω]
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T) (I : Set ℝ)
    (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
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
    (d.progressiveRealExtension hT (fun t w => calibratedLogPriceVolatility a M v (t.val, X w t))) J
  factorIntegral : d.IsContinuousLocalUnitClockItoIntegral hT μ filtration (fun t w => B w t)
    (d.progressiveRealExtension hT (fun t w => σ (t.val, (X w t).2))) L
  equations : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
    (X w t).1 = (X w ⟨0, le_rfl, hT⟩).1 + planarPathCoefficientIntegral
      (calibratedLogPriceDrift a M v) d.T hT t.val (X w) + J w t ∧
    (X w t).2 = (X w ⟨0, le_rfl, hT⟩).2 +
      planarPathCoefficientIntegral (fun z => b (z.1, z.2.2)) d.T hT t.val (X w) + L w t
  drift : d.HasIntegrableFactorDrift hT b μ X

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {I : Set ℝ} {a M b σ : ℝ × ℝ → ℝ} {v ρ : ℝ × (ℝ × ℝ) → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → VectorPath d.T}

local notation "E" => JointFactorPaths d.T
local notation "𝒢" => jointFactorPathFiltration d.T
local notation "Θ" => Icc (0 : ℝ) d.T
local notation "t₀" => (Subtype.mk 0 (left_mem_Icc.mpr hT.le) : Θ)

/-- The rotated noise on the joint path space is an input for both realizations. -/
private structure TriangularJointInput (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (Q : Measure (JointFactorPaths d.T)) : Prop where
  brownianB : FiniteHorizonBrownian d.T hT Q (jointFactorPathFiltration d.T)
    (fun t (z : JointFactorPaths d.T) => (z.2 t).1)
  brownianU : FiniteHorizonBrownian d.T hT Q (jointFactorPathFiltration d.T)
    (fun t (z : JointFactorPaths d.T) => (z.2 t).2)
  increments : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
    let Δ := fun z : JointFactorPaths d.T => z.2 t - z.2 s
    let δ : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
    Indep (jointFactorPathFiltration d.T s) (MeasurableSpace.comap Δ inferInstance) Q ∧
      HasLaw Δ ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) Q

private theorem TriangularCorrelatedSolution.canonical_input
    (S : d.TriangularCorrelatedSolution hT.le I a M b σ v ρ μ X)
    (hρ : Measurable ρ) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hbound : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ r) :
    ∃ Q : ProbabilityMeasure E,
      IdentDistrib (fun w => X w t₀) (fun z : E => z.1 t₀) μ Q ∧
      TriangularJointInput d hT.le Q := by
  let ℱ := relativeCompletedFiltration μ S.filtration
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  have hX (t) := (S.adapted t).mono (le_relativeCompletedFiltration μ S.filtration t) le_rfl
  obtain ⟨J,K,_,_,_,_,hU,_,_,hpair⟩ := d.exists_factor_first_rotation hT μ ℱ
    (fun t w => S.A w t) (fun t w => S.B w t) (fun t w => ρ (t.val,X w t))
    S.brownianA.relativeCompleted S.brownianB.relativeCompleted
    (fun w => (S.A w).continuous) (fun w => (S.B w).continuous)
    (adapted_path_coefficient_progressive ℱ X (fun t => (hX t).stronglyMeasurable) _ hρ)
    r hr hr₁ (fun t w => hbound t.val t.prop (X w t))
    (martingale_relativeCompleted_of_isFiniteMeasure μ S.filtration _ S.cross)
    (relativeCompletedFiltration_idempotent μ S.filtration)
  let W (w : Ω) : VectorPath d.T := (S.B w).prodMk (J w + K w)
  have hW (t) : Measurable[ℱ t] (fun w => W w t) :=
    (S.brownianB.relativeCompleted.stronglyAdapted t).measurable.prodMk (hU.stronglyAdapted t).measurable
  let F (w : Ω) : E := (X w,W w)
  have hF : Measurable F := (ContinuousMap.measurable_iff_eval.2
    (fun t => (hX t).mono (ℱ.le t) le_rfl)).prodMk
    (ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱ.le t) le_rfl))
  let Q := μ.map F
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  obtain ⟨hB,hU',hi⟩ := jointFactorPath_brownian hT.le μ ℱ X W hX hW
    S.brownianB.relativeCompleted hU (fun s t hst => (hpair s t hst).1)
  have eval₀ : Measurable (fun z : E => z.1 t₀) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst
  refine ⟨⟨Q,hQ⟩,⟨(eval₀.comp hF).aemeasurable,eval₀.aemeasurable,(Measure.map_map eval₀ hF).symm⟩,
    hB,hU',?_⟩
  intro s t hst Δ δ
  have hmΔ : Measurable Δ := ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval s).comp measurable_snd)
  exact ⟨hi s t hst, ⟨hmΔ.aemeasurable,(Measure.map_map hmΔ hF).trans (hpair s t hst).2.map_eq⟩⟩

variable (hI : IsOpen I) (ha : Measurable a) (hM : Measurable M) (hb : Measurable b)
    (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hρbound : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ r)
    (hm : TriangularLocalLogMomentH1 d.T M)
    (hCoef : TriangularLocalVarianceCoefficients d.T I a v)
    (hCorr : TriangularLocalCorrelationModulus d.T I ρ)
    (huniq : d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le
      (FactorFirstCoefficients.ofCalibrated a M b σ v ρ ha hM hb hσ hv hρ) I)

include hI hr hr₁ hρbound hm hCoef hCorr huniq

/-- Transport a correlated solution onto the common Brownian input, keeping its entire path law. -/
private theorem TriangularCorrelatedSolution.realize_on_input
    (S : d.TriangularCorrelatedSolution hT.le I a M b σ v ρ μ X)
    (Q : Measure E) [IsProbabilityMeasure Q] (hQ : TriangularJointInput d hT.le Q)
    (hi : IdentDistrib (fun w => X w t₀) (fun z : E => z.1 t₀) μ Q) :
    let ℱc := relativeCompletedFiltration Q 𝒢
    ∃ Y : E → VectorPath d.T, IdentDistrib X Y μ Q ∧
      StronglyAdapted ℱc (fun t w => Y w t) ∧
      (∀ᵐ w ∂Q, Y w t₀ = w.1 t₀) ∧
      (∀ᵐ w ∂Q, ∀ t, (Y w t).2 ∈ I) ∧
      d.HasTriangularLogEquations hT.le a M b σ v ρ Q ℱc Y
        (fun t z => (z.2 t).1) (fun t z => (z.2 t).2) := by
  intro ℱc
  let Z := jointFactorInput hT.le
  obtain ⟨W,_,hWB,hWU,_,G,_,hπ,h₀,hpast,_,hEq⟩ :=
    proposition152_strong_realization (hT := hT) I hI a ha M b σ v ρ hM hb hσ hv hρ
      r hr hr₁ hρbound μ S.filtration X S.adapted S.stays S.A S.B S.brownianA S.brownianB
      S.cross S.J S.L S.priceIntegral S.factorIntegral S.equations S.drift
      Q 𝒢 Z (measurable_jointFactorInput hT.le) (jointFactor_state_eval_measurable t₀)
      jointFactor_noise_eval_measurable (fun s t hst => (hQ.increments s t hst).1) hi
      (fun s t hst => (hQ.increments s t hst).2) hQ.brownianB hQ.brownianU huniq hm hCoef hCorr
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun t => (S.adapted t).mono (S.filtration.le t) le_rfl)
  let ℱ := relativeCompletedFiltration μ S.filtration
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hWB.stronglyAdapted t).mono (ℱ.le t)).measurable.prodMk
      ((hWU.stronglyAdapted t).mono (ℱ.le t)).measurable)
  let F (w : Ω) : E := (X w, W w)
  have hF : HasLaw F (μ.map F) μ := hasLaw_map (hXm.prodMk hWm).aemeasurable
  refine ⟨G ∘ Z, (hF.identDistrib hπ).comp measurable_fst, ?_, ?_, ?_, hEq⟩
  · exact fun t => (((jointFactor_state_eval_measurable t).mono
      (le_relativeCompletedFiltration (μ.map F) 𝒢 t) le_rfl).comp (hpast t)).stronglyMeasurable
  · exact h₀.mono (fun _ hw => congrArg Prod.fst hw)
  · apply ae_of_ae_map (p := fun z : E => ∀ t, (z.1 t).2 ∈ I) hπ.aemeasurable
    rw [hπ.map_eq]
    exact jointFactorPath_ae_stays_in μ X W hXm hWm I hI S.stays

private theorem TriangularJointInput.compare
    {Q : Measure E} [IsProbabilityMeasure Q] (hQ : TriangularJointInput d hT.le Q)
    (X' Y' : E → VectorPath d.T) :
    let ℱ := relativeCompletedFiltration Q 𝒢
    let B := fun t (z : E) => (z.2 t).1
    let U := fun t (z : E) => (z.2 t).2
    StronglyAdapted ℱ (fun t w => X' w t) → StronglyAdapted ℱ (fun t w => Y' w t) →
    d.HasTriangularLogEquations hT.le a M b σ v ρ Q ℱ X' B U →
    d.HasTriangularLogEquations hT.le a M b σ v ρ Q ℱ Y' B U →
    (∀ᵐ w ∂Q, X' w t₀ = Y' w t₀) →
    (∀ᵐ w ∂Q, ∀ t, (X' w t).2 ∈ I ∧ (Y' w t).2 ∈ I) → X' =ᵐ[Q] Y' := by
  intro ℱ B U haX haY heX heY hi hp
  have hpair (s t : Θ) (hst : s ≤ t) :
      let Δ := fun z : E => (B t z - B s z,U t z - U s z)
      let δ : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap Δ inferInstance) Q ∧
        HasLaw Δ ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) Q :=
    ⟨indep_relativeAeSigma_left Q (𝒢 s) _ (hQ.increments s t hst).1,(hQ.increments s t hst).2⟩
  exact proposition152_pathwise_uniqueness (hT := hT) I hI a M b σ v ρ ha hM hb hσ hv hρ
    r hr hr₁ hρbound hm hCoef hCorr Q ℱ B U hQ.brownianB.relativeCompleted
    hQ.brownianU.relativeCompleted (fun z => continuous_fst.comp z.2.continuous)
    (fun z => continuous_snd.comp z.2.continuous) hpair X' Y' haX haY heX heY hi hp huniq

/-- Two correlated triangular log-price solutions with the same coefficients and
initial joint distribution have the same joint path law on their respective bases. -/
theorem triangular_correlated_uniqueness_in_law
    (S : d.TriangularCorrelatedSolution hT.le I a M b σ v ρ μ X)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : Ω' → VectorPath d.T}
    (S' : d.TriangularCorrelatedSolution hT.le I a M b σ v ρ ν Y)
    (hinit : IdentDistrib (fun w => X w t₀) (fun w => Y w t₀) μ ν) :
    IdentDistrib X Y μ ν := by
  obtain ⟨Q,hi,hQ⟩ := S.canonical_input (hT := hT) hρ r hr hr₁ hρbound
  obtain ⟨X',hXX,haX,hiX,hpX,heX⟩ := S.realize_on_input (hT := hT)
    hI ha hM hb hσ hv hρ r hr hr₁ hρbound hm hCoef hCorr huniq (Q : Measure E) hQ hi
  obtain ⟨Y',hYY,haY,hiY,hpY,heY⟩ := S'.realize_on_input (hT := hT)
    hI ha hM hb hσ hv hρ r hr hr₁ hρbound hm hCoef hCorr huniq (Q : Measure E) hQ
    (hinit.symm.trans hi)
  have hXY : X' =ᵐ[(Q : Measure E)] Y' :=
    TriangularJointInput.compare (hT := hT) hI ha hM hb hσ hv hρ r hr hr₁ hρbound hm hCoef hCorr
      huniq hQ X' Y' haX haY heX heY
      ((hiX.and hiY).mono fun _ hz => hz.1.trans hz.2.symm)
      ((hpX.and hpY).mono fun _ hz t => ⟨hz.1 t,hz.2 t⟩)
  exact (hXX.trans (IdentDistrib.of_ae_eq hXX.aemeasurable_snd hXY)).trans hYY.symm

end LSV.OriginalLSVCoefficientValues
