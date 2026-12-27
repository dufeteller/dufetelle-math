/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedFactorFirstLaw

/-! Equations for a prescribed scalar coordinate of a continuous planar
state on a basis with two Brownian drivers. -/

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

namespace LSV

/-- Borel drift and the two Brownian coefficients for a scalar coordinate. -/
structure TwoDriverScalarCoefficients where
  drift : ℝ × (ℝ × ℝ) → ℝ
  diffusion₁ : ℝ × (ℝ × ℝ) → ℝ
  diffusion₂ : ℝ × (ℝ × ℝ) → ℝ
  drift_measurable : Measurable drift
  diffusion₁_measurable : Measurable diffusion₁
  diffusion₂_measurable : Measurable diffusion₂

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The coordinate equation, with its pathwise Lebesgue integral and
both genuine local Itô integrals on the given basis. -/
def HasTwoDriverCoordinate (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (U V : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ U
      (d.progressiveRealExtension hT (fun t ξ => c.diffusion₁ (t.val,X ξ t))) J ∧
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ V
      (d.progressiveRealExtension hT (fun t ξ => c.diffusion₂ (t.val,X ξ t))) K ∧
    ∀ᵐ ξ ∂μ, ∀ t,
      i (X ξ t) = i (X ξ ⟨0,le_rfl,hT⟩) + (J ξ t+K ξ t) +
        planarPathCoefficientIntegral c.drift d.T hT t (X ξ)

/-- Transport both integrals and the drift identity under the same
adapted law-preserving map. -/
theorem HasTwoDriverCoordinate.pullback
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {c : TwoDriverScalarCoefficients} {i : ℝ × ℝ → ℝ}
    {μ : Measure Ω₀} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration ν 𝒢 = 𝒢)
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀)}
    {X : Ω₀ → VectorPath d.T} (hXa : StronglyAdapted ℱ (fun t w => X w t))
    {U V : Icc (0 : ℝ) d.T → Ω₀ → ℝ}
    (hUa : StronglyAdapted ℱ U) (hVa : StronglyAdapted ℱ V)
    (hUc : ∀ w, Continuous (U · w)) (hVc : ∀ w, Continuous (V · w))
    (hSDE : d.HasTwoDriverCoordinate hT.le c i μ ℱ X U V)
    (π : Ω → Ω₀) (hπ : Measurable π) (hm : HasLaw π μ ν)
    (ha : ∀ t, Measurable[𝒢 t, ℱ t] π)
    {U' V' : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hU' : FiniteHorizonBrownian d.T hT.le ν 𝒢 U')
    (hV' : FiniteHorizonBrownian d.T hT.le ν 𝒢 V')
    (hU'c : ∀ w, Continuous (U' · w)) (hV'c : ∀ w, Continuous (V' · w))
    (hUe : ∀ᵐ w ∂ν, ∀ t, U t (π w) = U' t w)
    (hVe : ∀ᵐ w ∂ν, ∀ t, V t (π w) = V' t w) :
    d.HasTwoDriverCoordinate hT.le c i ν 𝒢 (X ∘ π) U' V' := by
  obtain ⟨J,K,hJ,hK,hE⟩ := hSDE
  have hj := adapted_path_coefficient_progressive ℱ X hXa c.diffusion₁ c.diffusion₁_measurable
  have hk := adapted_path_coefficient_progressive ℱ X hXa c.diffusion₂ c.diffusion₂_measurable
  have hJ' := hJ.pullback (hT := hT) hUa hUc hj π hπ hm ha hcomplete U' hU' hU'c hUe
  have hK' := hK.pullback (hT := hT) hVa hVc hk π hπ hm ha hcomplete V' hV' hV'c hVe
  rw [← hm.map_eq] at hE
  exact ⟨J ∘ π,K ∘ π,hJ',hK',ae_of_ae_map hm.aemeasurable hE⟩

/-- Both coordinate integrals persist upon relative completion. -/
theorem HasTwoDriverCoordinate.relativeCompleted
    {Ω : Type*} [MeasurableSpace Ω] {c : TwoDriverScalarCoefficients} {i : ℝ × ℝ → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {X : Ω → VectorPath d.T} (hXa : StronglyAdapted ℱ (fun t w => X w t))
    {U V : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U) (hV : FiniteHorizonBrownian d.T hT.le μ ℱ V)
    (hUc : ∀ w, Continuous (U · w)) (hVc : ∀ w, Continuous (V · w))
    (h : d.HasTwoDriverCoordinate hT.le c i μ ℱ X U V) :
    d.HasTwoDriverCoordinate hT.le c i μ (relativeCompletedFiltration μ ℱ) X U V :=
  h.pullback (hT := hT) μ _ (relativeCompletedFiltration_idempotent μ ℱ) hXa
    hU.stronglyAdapted hV.stronglyAdapted hUc hVc id measurable_id HasLaw.id
    (fun t => measurable_id.mono (le_relativeCompletedFiltration μ ℱ t) le_rfl)
    hU.relativeCompleted hV.relativeCompleted hUc hVc
    (ae_of_all _ (fun _ _ => rfl)) (ae_of_all _ (fun _ _ => rfl))

end OriginalLSVCoefficientValues
end LSV
