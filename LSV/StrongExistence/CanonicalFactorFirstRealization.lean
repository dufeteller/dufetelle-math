/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalCouplingDecoder
import LSV.StrongExistence.CanonicalFactorFirstCoupling

/-! Transfer of the entire factor-first solution once the conditional
coupling has been proved diagonal. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- A diagonal canonical coupling realizes the same law on a basis carrying
the prescribed input law. The composed decoder is adapted modulo null sets
and its three stochastic integrals satisfy the actual factor-first equations. -/
theorem factor_first_realization_of_diagonal
    (H : WholeSpaceGeneratorFluxes C) (μ : Measure (VectorPath d.T)) [IsProbabilityMeasure μ]
    (I : VectorPath d.T → (ℝ × ℝ) × VectorPath d.T) (hI : Measurable I)
    (hI₀ : Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
      ⟨0, le_rfl, hT.le⟩] (fun w => (I w).1))
    (hW : ∀ t, Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t]
      (fun w => (I w).2 t))
    (hind : ∀ s t, s ≤ t → Indep (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) s)
      (MeasurableSpace.comap (fun w => (I w).2 t - (I w).2 s) inferInstance) μ)
    (hsource : C.HasFactorFirstEquations μ (relativeCompletedFiltration μ
      (planarNaturalPathFiltration d.T)) id (fun t w => ((I w).2 t).1) (fun t w => ((I w).2 t).2))
    (hd : ∀ᵐ w ∂(duplicateLaw (μ.map I) (condDistrib id I μ)), w.2.1 = w.2.2)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z) (hLaw : HasLaw Z (μ.map I) ν)
    (hZ₀ : Measurable[𝒢 ⟨0, le_rfl, hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hB : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).2)) :
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
      C.HasFactorFirstEquations ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  let 𝒢c := relativeCompletedFiltration ν 𝒢
  obtain ⟨G, hG, hreal, hfac⟩ := canonicalCoupling_decoder_of_diagonal hT.le μ I hI ℱ
    (fun t => le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t) hI₀ hW hind hd
  obtain ⟨hπ, he, ha⟩ :=
    canonicalDecoder_pullback hT.le μ ν 𝒢 I hI G hG hreal hfac Z hZ hLaw hZ₀ hZw
  have hBe : ∀ᵐ w ∂ν, ∀ t, ((I (G (Z w))).2 t).1 = ((Z w).2 t).1 :=
    he.mono (fun _ hw t => congrArg (fun z : (ℝ × ℝ) × VectorPath d.T => (z.2 t).1) hw)
  have hUe : ∀ᵐ w ∂ν, ∀ t, ((I (G (Z w))).2 t).2 = ((Z w).2 t).2 :=
    he.mono (fun _ hw t => congrArg (fun z : (ℝ × ℝ) × VectorPath d.T => (z.2 t).2) hw)
  refine ⟨G, hG, hπ, he, ha, ?_⟩
  exact HasFactorFirstEquations.pullback H μ ν 𝒢c (relativeCompletedFiltration_idempotent ν 𝒢)
    (fun t w => ((I w).2 t).1) (fun t w => ((I w).2 t).2)
    (fun t => (measurable_fst.comp (hW t)).stronglyMeasurable)
    (fun t => (measurable_snd.comp (hW t)).stronglyMeasurable)
    (fun w => continuous_fst.comp (I w).2.continuous)
    (fun w => continuous_snd.comp (I w).2.continuous) hsource (G ∘ Z) (hG.comp hZ) hπ ha
    _ _ hB hU (fun w => continuous_fst.comp (Z w).2.continuous)
    (fun w => continuous_snd.comp (Z w).2.continuous) hBe hUe

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
