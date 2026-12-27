/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicConditionalLaw

/-! Section 15.9: one-time uniqueness and a regular frozen moment imply
path-law uniqueness for the calibrated stochastic solutions. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- A calibrated torus law has a strong realization of its specified
coefficient, with the original conditional variance. -/
theorem periodic_calibrated_strong_realization
    (a M : ℝ × AddCircle Lx → ℝ) (ha : Measurable a) (hM : Measurable M)
    (v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (hv : Measurable v)
    (f : TorusTwoDriverCoefficients Lx Ly)
    (hreg : PlanarLocalOneSidedBounds d.T (torusFixedMomentLogPrice a M v ha hM hv).lift f.lift)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (W : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hV : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a M v ha hM hv) Prod.fst μ ℱ X
      (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hCal : HasTorusConditionalPriceCalibration hT.le μ X M v)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (AddCircle Lx × AddCircle Ly) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => (Z w).1) μ ν)
    (hZinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (𝒢 s) (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν ∧
        HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZV : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    ∃ G : (AddCircle Lx × AddCircle Ly) × VectorPath d.T →
        C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly), Measurable G ∧
      let Y := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      IdentDistrib X Y μ ν ∧ (∀ᵐ w ∂ν, Y w ⟨0,le_rfl,hT.le⟩ = (Z w).1) ∧
      (∀ t, Measurable[𝒢c t] (fun w => Y w t)) ∧
      d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a M v ha hM hv) Prod.fst ν 𝒢c Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      d.HasTorusTwoDriverCoordinate hT.le f Prod.snd ν 𝒢c Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      HasTorusConditionalPriceCalibration hT.le ν Y M v := by
  obtain ⟨G,hG,hLaw,h₀,hY,hp,hf⟩ := d.periodic_twoDriver_strong_realization (hT := hT)
    (torusFixedMomentLogPrice a M v ha hM hv) f hreg μ ℱ X W hX hU hV hinc hXp hXf
    ν 𝒢 Z hZ hZ₀ hZw hZinit hZinc hZU hZV
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  exact ⟨G,hG,hLaw,h₀,hY,hp,hf,hCal.congr_path_law hT.le hXm (hG.comp hZ) hLaw hM hv⟩

/-- When the one-time laws are identified, the moments originally associated
with either solution can be replaced by the regular version of the first.
The resulting equality holds across different Brownian bases. -/
theorem periodic_calibrated_path_law_eq_of_time_law_eq
    (a M N : ℝ × AddCircle Lx → ℝ) (ha : Measurable a) (hM : Measurable M) (hN : Measurable N)
    (v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (hv : Measurable v)
    (f : TorusTwoDriverCoefficients Lx Ly)
    (hreg : PlanarLocalOneSidedBounds d.T (torusFixedMomentLogPrice a M v ha hM hv).lift f.lift)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ℱ' : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω'))
    (X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (W : Ω → VectorPath d.T)
    (Y : Ω' → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (V : Ω' → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t)) (hY : ∀ t, Measurable[ℱ' t] (fun w => Y w t))
    (hW₁ : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hW₂ : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hV₁ : FiniteHorizonBrownian d.T hT.le ν ℱ' (fun t w => (V w t).1))
    (hV₂ : FiniteHorizonBrownian d.T hT.le ν ℱ' (fun t w => (V w t).2))
    (hWinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hVinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ' s) (MeasurableSpace.comap (fun w => V w t-V w s) inferInstance) ν ∧
        HasLaw (fun w => V w t-V w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a M v ha hM hv) Prod.fst μ ℱ X
      (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYp : d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a N v ha hN hv) Prod.fst ν ℱ' Y
      (fun t w => (V w t).1) (fun t w => (V w t).2))
    (hYf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd ν ℱ' Y (fun t w => (V w t).1) (fun t w => (V w t).2))
    (hMcal : HasTorusConditionalPriceCalibration hT.le μ X M v)
    (hNcal : HasTorusConditionalPriceCalibration hT.le ν Y N v)
    (hLaw : ∀ t : Icc (0 : ℝ) d.T, IdentDistrib (fun w => X w t) (fun w => Y w t) μ ν) :
    IdentDistrib X Y μ ν := by
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hc₁ (w : Ω') : Continuous (fun t => (V w t).1) := continuous_fst.comp (V w).continuous
  have hc₂ (w : Ω') : Continuous (fun t => (V w t).2) := continuous_snd.comp (V w).continuous
  have hYp' := torus_price_equation_of_common_time_laws (hT := hT)
    a ha M N hM hN v hv hXm hY (ae_of_all _ (fun t => hLaw (scalarTimeClamp d.T hT.le t)))
    hMcal hNcal hV₁ hV₂ hc₁ hc₂ hYp
  have hYf' := hYf.congr_at_occupation (hT := hT) f f Prod.snd hY hV₁ hV₂ hc₁ hc₂
    (ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨rfl,rfl,rfl⟩)
  exact d.periodic_twoDriver_uniqueness_in_law (hT := hT)
    (torusFixedMomentLogPrice a M v ha hM hv) f hreg μ ν ℱ (relativeCompletedFiltration ν ℱ')
    X W Y V hX (fun t => (hY t).mono (le_relativeCompletedFiltration ν ℱ' t) le_rfl)
    hW₁ hW₂ hV₁.relativeCompleted hV₂.relativeCompleted hWinc
    (fun s t hst => ⟨indep_relativeAeSigma_left ν (ℱ' s) _ (hVinc s t hst).1,(hVinc s t hst).2⟩)
    hXp hXf hYp' hYf' (hLaw ⟨0,le_rfl,hT.le⟩)

/-- The same replacement gives indistinguishability when the Brownian
inputs and initial torus state are shared. -/
theorem periodic_calibrated_pathwise_eq_of_time_law_eq
    (a M N : ℝ × AddCircle Lx → ℝ) (ha : Measurable a) (hM : Measurable M) (hN : Measurable N)
    (v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (hv : Measurable v)
    (f : TorusTwoDriverCoefficients Lx Ly)
    (hreg : PlanarLocalOneSidedBounds d.T (torusFixedMomentLogPrice a M v ha hM hv).lift f.lift)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X Y : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (W : Ω → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t)) (hY : ∀ t, Measurable[ℱ t] (fun w => Y w t))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hV : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a M v ha hM hv) Prod.fst μ ℱ X
      (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYp : d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a N v ha hN hv) Prod.fst μ ℱ Y
      (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ Y (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hMcal : HasTorusConditionalPriceCalibration hT.le μ X M v)
    (hNcal : HasTorusConditionalPriceCalibration hT.le μ Y N v)
    (hLaw : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), IdentDistrib
      (fun w => X w (scalarTimeClamp d.T hT.le t)) (fun w => Y w (scalarTimeClamp d.T hT.le t)) μ μ)
    (hinit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = Y w ⟨0,le_rfl,hT.le⟩) :
    X =ᵐ[μ] Y := by
  let p := torusFixedMomentLogPrice a M v ha hM hv
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hc₁ (w : Ω) : Continuous (fun t => (W w t).1) := continuous_fst.comp (W w).continuous
  have hc₂ (w : Ω) : Continuous (fun t => (W w t).2) := continuous_snd.comp (W w).continuous
  have hYp' := torus_price_equation_of_common_time_laws (hT := hT)
    a ha M N hM hN v hv hXm hY hLaw hMcal hNcal hU hV hc₁ hc₂ hYp
  exact d.periodic_twoDriver_pathwise_uniqueness (hT := hT) p f hreg μ (relativeCompletedFiltration μ ℱ)
    X Y W (fun t => (hX t).mono (le_relativeCompletedFiltration μ ℱ t) le_rfl)
    (fun t => (hY t).mono (le_relativeCompletedFiltration μ ℱ t) le_rfl)
    hU.relativeCompleted hV.relativeCompleted
    (fun s t hst => ⟨indep_relativeAeSigma_left μ (ℱ s) _ (hinc s t hst).1,(hinc s t hst).2⟩)
    (hXp.congr_at_occupation (hT := hT) p p _ hX hU hV hc₁ hc₂ (ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨rfl,rfl,rfl⟩))
    (hXf.congr_at_occupation (hT := hT) f f _ hX hU hV hc₁ hc₂ (ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨rfl,rfl,rfl⟩))
    hYp' (hYf.congr_at_occupation (hT := hT) f f _ hY hU hV hc₁ hc₂ (ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨rfl,rfl,rfl⟩)) hinit

end LSV.OriginalLSVCoefficientValues
