/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedFactorFirstLaw
import LSV.StrongExistence.CanonicalCouplingDecoder
import LSV.StrongExistence.VectorBrownianInputLaw

/-! Conditional coupling and transport for a specified factor-first law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- After diagonalization, the common initial law and the Brownian
increment laws determine the input law on any prescribed basis. The
adapted decoder transfers the actual equations and integrals to it. -/
theorem specified_factor_first_realization_of_diagonal
    (c : FactorFirstCoefficients) (μ : Measure (VectorPath d.T)) [IsProbabilityMeasure μ]
    (I : VectorPath d.T → (ℝ × ℝ) × VectorPath d.T) (hI : Measurable I)
    (hI₀ : Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
      ⟨0, le_rfl, hT.le⟩] (fun w => (I w).1))
    (hW : ∀ t, Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t]
      (fun w => (I w).2 t))
    (hW₀ : ∀ᵐ w ∂μ, (I w).2 ⟨0, le_rfl, hT.le⟩ = 0)
    (hind : ∀ s t, s ≤ t → Indep (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) s)
      (MeasurableSpace.comap (fun w => (I w).2 t - (I w).2 s) inferInstance) μ)
    (hsource : d.HasSpecifiedFactorFirstEquations hT.le c μ (relativeCompletedFiltration μ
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
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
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
  exact HasSpecifiedFactorFirstEquations.pullback (hT := hT) c μ ν 𝒢c (relativeCompletedFiltration_idempotent ν 𝒢)
    (fun t w => ((I w).2 t).1) (fun t w => ((I w).2 t).2)
    (fun t => (measurable_fst.comp (hW t)).stronglyMeasurable)
    (fun t => (measurable_snd.comp (hW t)).stronglyMeasurable)
    (fun w => continuous_fst.comp (I w).2.continuous)
    (fun w => continuous_snd.comp (I w).2.continuous) hsource (G ∘ Z) (hG.comp hZ) hπ ha
    _ _ hB hU (fun w => continuous_fst.comp (Z w).2.continuous)
    (fun w => continuous_snd.comp (Z w).2.continuous) hBe hUe

/-- The shared-input coupling of a specified canonical weak law consists
of two actual solutions of its factor-first equations. -/
theorem specified_factor_first_coupling
    (c : FactorFirstCoefficients) (μ : Measure (VectorPath d.T)) [IsProbabilityMeasure μ]
    (W : VectorPath d.T → VectorPath d.T) (hWm : Measurable W)
    (hB : FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T))
      (fun t w => (W w t).1))
    (hU : FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T))
      (fun t w => (W w t).2))
    (hind : ∀ s t, s ≤ t → Indep (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) s)
      (MeasurableSpace.comap (fun w => W w t - W w s) inferInstance) μ)
    (hvec : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      HasLaw (fun w => W w t - W w s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ)
    (hsource : d.HasSpecifiedFactorFirstEquations hT.le c μ (relativeCompletedFiltration μ
      (planarNaturalPathFiltration d.T)) id (fun t w => (W w t).1) (fun t w => (W w t).2)) :
    let I := fun (w : VectorPath d.T) => (w ⟨0,le_rfl,hT.le⟩, W w)
    let R := duplicateLaw (μ.map I) (condDistrib id I μ)
    let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
    let B' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
    let U' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
    FiniteHorizonBrownian d.T hT.le R 𝒢 B' ∧ FiniteHorizonBrownian d.T hT.le R 𝒢 U' ∧
    Martingale (fun t w => B' t w * U' t w) 𝒢 R ∧
    HasLaw (fun w => w.2.1) μ R ∧ HasLaw (fun w => w.2.2) μ R ∧
    (∀ᵐ w ∂R, I w.2.1 = w.1 ∧ I w.2.2 = w.1) ∧
    d.HasSpecifiedFactorFirstEquations hT.le c R 𝒢 (fun w => w.2.1) B' U' ∧
    d.HasSpecifiedFactorFirstEquations hT.le c R 𝒢 (fun w => w.2.2) B' U' := by
  intro I R 𝒢 B' U'
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hI : Measurable I := (ContinuousMap.measurable_eval _).prodMk hWm
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R duplicateLaw; infer_instance
  have hc : relativeCompletedFiltration R 𝒢 = 𝒢 := relativeCompletedFiltration_idempotent R _
  have hI₀ : Measurable[ℱ ⟨0,le_rfl,hT.le⟩] (fun w => (I w).1) := by
    let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
    have hh : Measurable[planarNaturalPathFiltration d.T t₀] (fun w : VectorPath d.T => w t₀) := by
      rw [planarNaturalPathFiltration_eq_comap]
      have h := (ContinuousMap.measurable_eval t₀).comp (comap_measurable (planarStoppedPath t₀))
      simpa only [Function.comp_def, planarStoppedPath_apply, min_self] using h
    exact hh.mono (le_relativeCompletedFiltration μ _ t₀) le_rfl
  obtain ⟨hB',hU',hvecInd,hnoise⟩ :=
    canonicalCoupling_common_brownian hT.le μ I hI hI₀ hB hU hind
  have hBU : Martingale (fun t w => B' t w * U' t w) 𝒢 R :=
    brownian_product_martingale_of_vector_increments R 𝒢 B' U' hB' hU'
      (fun s t hst => ⟨hvecInd s t hst,canonicalCoupling_common_increment_hasLaw μ I hI s t _ (hvec s t hst)⟩)
  obtain ⟨hl,hr,_⟩ := canonical_duplicate_projections μ I hI
  have hcopy (π : CoupledVectorPaths (ℝ × ℝ) d.T → VectorPath d.T) (hπ : Measurable π)
      (hLaw : HasLaw π μ R) (ha : ∀ t, Measurable[𝒢 t,ℱ t] π)
      (he : ∀ᵐ w ∂R, I (π w) = w.1) : d.HasSpecifiedFactorFirstEquations hT.le c R 𝒢 π B' U' := by
    have hBe : ∀ᵐ w ∂R, ∀ t, (W (π w) t).1 = B' t w := he.mono (fun _ hw t =>
      congrArg (fun p : (ℝ × ℝ) × VectorPath d.T => (p.2 t).1) hw)
    have hUe : ∀ᵐ w ∂R, ∀ t, (W (π w) t).2 = U' t w := he.mono (fun _ hw t =>
      congrArg (fun p : (ℝ × ℝ) × VectorPath d.T => (p.2 t).2) hw)
    exact HasSpecifiedFactorFirstEquations.pullback (hT := hT) c μ R 𝒢 hc _ _ hB.stronglyAdapted hU.stronglyAdapted
      (fun w => continuous_fst.comp (W w).continuous) (fun w => continuous_snd.comp (W w).continuous)
      hsource π hπ hLaw ha B' U' hB' hU'
      (fun w => continuous_fst.comp w.1.2.continuous) (fun w => continuous_snd.comp w.1.2.continuous) hBe hUe
  refine ⟨hB',hU',hBU,hl,hr,hnoise,?_,?_⟩
  · exact hcopy _ (measurable_fst.comp measurable_snd) hl
      (fun t => (canonicalCoupling_projections_adapted μ I hI t).1) (hnoise.mono (fun _ h => h.1))
  · exact hcopy _ (measurable_snd.comp measurable_snd) hr
      (fun t => (canonicalCoupling_projections_adapted μ I hI t).2) (hnoise.mono (fun _ h => h.2))

end LSV.OriginalLSVCoefficientValues
