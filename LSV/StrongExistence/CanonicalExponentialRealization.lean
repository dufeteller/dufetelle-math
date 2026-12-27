/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalCouplingDecoder
import LSV.StrongExistence.CanonicalExponentialFactorFirstCoupling
import LSV.StrongExistence.VectorBrownianInputLaw

/-! Realization of the calibrated law, with the actual exponential-price
integrals, on a prescribed initial and Brownian basis. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- After diagonalization, the common initial law and the Brownian
increment laws determine the input law on any prescribed basis. The
adapted decoder transfers the actual equations and integrals to it. -/
theorem exponential_factor_first_realization_of_diagonal
    (H : WholeSpaceGeneratorFluxes C) (μ : Measure (VectorPath d.T)) [IsProbabilityMeasure μ]
    (I : VectorPath d.T → (ℝ × ℝ) × VectorPath d.T) (hI : Measurable I)
    (hI₀ : Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
      ⟨0, le_rfl, hT.le⟩] (fun w => (I w).1))
    (hW : ∀ t, Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t]
      (fun w => (I w).2 t))
    (hW₀ : ∀ᵐ w ∂μ, (I w).2 ⟨0, le_rfl, hT.le⟩ = 0)
    (hind : ∀ s t, s ≤ t → Indep (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) s)
      (MeasurableSpace.comap (fun w => (I w).2 t - (I w).2 s) inferInstance) μ)
    (hsource : C.HasExponentialFactorFirstEquations μ (relativeCompletedFiltration μ
      (planarNaturalPathFiltration d.T)) id (fun t w => ((I w).2 t).1) (fun t w => ((I w).2 t).2))
    (hd : ∀ᵐ w ∂(duplicateLaw (μ.map I) (condDistrib id I μ)), w.2.1 = w.2.2)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0, le_rfl, hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZw₀ : ∀ᵐ w ∂ν, (Z w).2 ⟨0, le_rfl, hT.le⟩ = 0)
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) ν)
    (hinit : IdentDistrib (fun w => (I w).1) (fun w => (Z w).1) μ ν)
    (hincr : ∀ s t, s ≤ t → IdentDistrib (fun w => (I w).2 t - (I w).2 s)
      (fun w => (Z w).2 t - (Z w).2 s) μ ν)
    (hB : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).2)) :
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
      C.HasExponentialFactorFirstEquations ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  let 𝒢c := relativeCompletedFiltration ν 𝒢
  have hInputs : IdentDistrib I Z μ ν := by
    have he := vector_brownian_input_identDistrib hT.le μ ν ℱ 𝒢 _ _ hI₀ hZ₀ hinit
      (fun w => (I w).2) (fun w => (Z w).2) hW hZw hW₀ hZw₀ hind hZind hincr
    exact he
  have hLaw : HasLaw Z (μ.map I) ν := ⟨hZ.aemeasurable, hInputs.map_eq.symm⟩
  obtain ⟨G, hG, hreal, hfac⟩ := canonicalCoupling_decoder_of_diagonal hT.le μ I hI ℱ
    (fun t => le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t) hI₀ hW hind hd
  obtain ⟨hπ, he, ha⟩ :=
    canonicalDecoder_pullback hT.le μ ν 𝒢 I hI G hG hreal hfac Z hZ hLaw hZ₀ hZw
  have hBe : ∀ᵐ w ∂ν, ∀ t, ((I (G (Z w))).2 t).1 = ((Z w).2 t).1 :=
    he.mono (fun _ hw t => congrArg (fun z : (ℝ × ℝ) × VectorPath d.T => (z.2 t).1) hw)
  have hUe : ∀ᵐ w ∂ν, ∀ t, ((I (G (Z w))).2 t).2 = ((Z w).2 t).2 :=
    he.mono (fun _ hw t => congrArg (fun z : (ℝ × ℝ) × VectorPath d.T => (z.2 t).2) hw)
  refine ⟨G, hG, hπ, he, ha, ?_⟩
  exact HasExponentialFactorFirstEquations.pullback H μ ν 𝒢c (relativeCompletedFiltration_idempotent ν 𝒢)
    (fun t w => ((I w).2 t).1) (fun t w => ((I w).2 t).2)
    (fun t => (measurable_fst.comp (hW t)).stronglyMeasurable)
    (fun t => (measurable_snd.comp (hW t)).stronglyMeasurable)
    (fun w => continuous_fst.comp (I w).2.continuous)
    (fun w => continuous_snd.comp (I w).2.continuous) hsource (G ∘ Z) (hG.comp hZ) hπ ha
    _ _ hB hU (fun w => continuous_fst.comp (Z w).2.continuous)
    (fun w => continuous_snd.comp (Z w).2.continuous) hBe hUe

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
