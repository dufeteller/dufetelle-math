/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FixedMomentPlanarCoefficients
import LSV.StrongExistence.CanonicalLocalItoIntegral
import LSV.StrongExistence.StoppedTwoDriverComparison
import LSV.StrongExistence.FactorFirstRotation
import LSV.StrongExistence.FactorFirstPrice
import LSV.StrongExistence.JointFactorFirstEquations

/-! The price-first Brownian rotation on the arbitrary weak basis in (15.1). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

private theorem brownian_zero_local_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w)) :
    ∃ J : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (fun _ _ => 0) J ∧
        ∀ᵐ w ∂μ, ∀ t, J w t = 0 := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let τ : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let O : Icc (0 : ℝ) d.T → Ω → ℝ := fun _ _ => 0
  have hp : IsStronglyProgressive ℱ O := fun _ => stronglyMeasurable_const
  obtain ⟨J,hJ⟩ := d.brownian_exists_continuous_local_unitClockIntegral_of_ae (hT := hT)
    μ ℱ W O hW hWc hp (ae_of_all _ (fun _ => by simp [O,progressiveRealExtension]))
  rw [hc] at hJ
  obtain ⟨_,_,hQ⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
    hc W O hW hWc hp J hJ (fun _ => τ) (isStoppingTime_const ℱ _) 0 le_rfl
    (ae_of_all _ (fun _ _ => by simp [O,progressiveRealExtension]))
  have hQ' : Martingale (fun t w => (J w t)^2) ℱ μ := by
    have ht (t : Icc (0 : ℝ) d.T) : min t τ = t := min_eq_left t.2.2
    simpa [ht, O,progressiveRealExtension,stoppedBracketDensity] using hQ
  have hpoint (t : Icc (0 : ℝ) d.T) : ∀ᵐ w ∂μ, J w t = 0 := by
    have hmean := hQ'.setIntegral_eq (show t₀ ≤ t from t.2.1) MeasurableSet.univ
    have hJ₀ : (∫ w, (J w t₀)^2 ∂μ) = 0 := by
      calc
        _ = ∫ _ : Ω, (0 : ℝ) ∂μ := ?_
        _ = 0 := integral_zero Ω ℝ
      apply integral_congr_ae
      filter_upwards [hJ.initial_zero] with w hw
      change (J w t₀)^2 = 0
      rw [show t₀ = ⊥ from rfl,hw]
      norm_num
    simp only [Measure.restrict_univ, hJ₀] at hmean
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun w => sq_nonneg (J w t)))
      (hQ'.integrable t)).1 hmean.symm
    exact hz.mono (fun _ hw => sq_eq_zero_iff.mp hw)
  refine ⟨J,hJ,ae_all_eq_of_continuous μ (fun w t => J w t) (fun _ _ => 0) ?_ hpoint⟩
  exact ae_of_all _ (fun w => ⟨(J w).continuous,continuous_const⟩)

set_option maxHeartbeats 4200000 in
/-- Keep the original price noise and rotate the original factor noise.
The same weak path then satisfies both price-first coordinate equations. -/
theorem arbitrary_fixedMoment_price_first_rotation
    (a M b η : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hη : Measurable η)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hGap : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (A B : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t * B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (S K : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hS : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => Real.sqrt (fixedMomentVariance a M v (t.val,X w t)))) S)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => η (t.val,(X w t).2))) K)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + S w t +
        planarPathCoefficientIntegral (fun z => -fixedMomentVariance a M v z/2) d.T hT.le t.val (X w) ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 + K w t +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w)) :
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ W : Ω → VectorPath d.T,
      (∀ w t, (W w t).1 = A w t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱc (fun t w => (W w t).1) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱc (fun t w => (W w t).2) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (ℱc s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
      d.HasTwoDriverCoordinate hT.le (fixedMomentLogPrice a M v ha hM hv) Prod.fst μ ℱc X
        (fun t w => (W w t).1) (fun t w => (W w t).2) ∧
      d.HasTwoDriverCoordinate hT.le (fixedMomentFactor b η ρ hb hη hρ) Prod.snd μ ℱc X
        (fun t w => (W w t).1) (fun t w => (W w t).2) := by
  intro ℱc
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let corr (t : Icc (0 : ℝ) d.T) (w : Ω) := ρ (t.val,X w t)
  let η₀ (z : ℝ × (ℝ × ℝ)) := η (z.1,z.2.2)
  let ηX (t : Icc (0 : ℝ) d.T) (w : Ω) := η₀ (t.val,X w t)
  let σ₀ (z : ℝ × (ℝ × ℝ)) := Real.sqrt (fixedMomentVariance a M v z)
  have hσ₀ : Measurable σ₀ := (fixedMomentLogPrice a M v ha hM hv).diffusion₁_measurable
  have hη₀ : Measurable η₀ := hη.comp (measurable_fst.prodMk measurable_snd.snd)
  have hXc : StronglyAdapted ℱc (fun t w => X w t) :=
    fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t)
  have hcorr := adapted_path_coefficient_progressive ℱc X hXc ρ hρ
  have hηX := adapted_path_coefficient_progressive ℱc X hXc η₀ hη₀
  have hSc := hS.relativeCompleted (hT := hT) hA (fun w => (A w).continuous)
    (adapted_path_coefficient_progressive ℱ X hXa σ₀ hσ₀)
  have hKc := hK.relativeCompleted (hT := hT) hB (fun w => (B w).continuous)
    (adapted_path_coefficient_progressive ℱ X hXa η₀ hη₀)
  have hBA := martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hAB
  simp only [mul_comm (A _ _) (B _ _)] at hBA
  have hAc := hA.relativeCompleted
  have hBc := hB.relativeCompleted
  have hc := relativeCompletedFiltration_idempotent μ ℱ
  obtain ⟨J,L,_,_,_,_,hV,hAV,hBV,hpair⟩ := d.exists_factor_first_rotation hT μ ℱc
    (fun t w => B w t) (fun t w => A w t) corr hBc hAc
    (fun w => (B w).continuous) (fun w => (A w).continuous) hcorr r hr hr₁
    (fun t w => hGap t.val t.2 (X w t)) hBA hc
  let V (t : Icc (0 : ℝ) d.T) (w : Ω) := J w t+L w t
  have hVc (w : Ω) : Continuous (V · w) := (J w).continuous.add (L w).continuous
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := d.exists_factor_first_price_integrals hT μ ℱc hc
    (fun t w => B w t) (fun t w => A w t) V ηX corr hBc hAc hV
    (fun w => (B w).continuous) (fun w => (A w).continuous) hVc hηX hcorr
    (fun t w => (hGap t.val t.2 (X w t)).trans hr₁.le) hBA hBV hAV K hKc
  obtain ⟨N,hN,hN₀⟩ := brownian_zero_local_integral (hT := hT) hc V hV hVc
  let W : Ω → VectorPath d.T := fun w => (A w).prodMk (J w+L w)
  refine ⟨W,(fun _ _ => rfl),hAc,hV,hpair,⟨S,N,hSc,hN,?_⟩,⟨P,Q,hP,hQ,?_⟩⟩
  · filter_upwards [hEq,hN₀] with w hw hn t
    change (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + (S w t+N w t) +
      planarPathCoefficientIntegral (fun z => -fixedMomentVariance a M v z/2) d.T hT.le t.val (X w)
    rw [hn t,add_zero]
    exact (hw t).1
  · filter_upwards [hEq,hPQ] with w hw hq t
    change (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 + (P w t+Q w t) +
      planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w)
    rw [← hq t]
    exact (hw t).2

end LSV.OriginalLSVCoefficientValues
