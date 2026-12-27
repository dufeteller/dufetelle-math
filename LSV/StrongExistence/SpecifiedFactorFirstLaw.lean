/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalCouplingBrownian
import LSV.StrongExistence.CanonicalExponentialFactorFirst
import LSV.StrongExistence.BrownianProductMartingale
import LSV.StrongExistence.LocalUnitClockPullback

/-! Genuine factor-first equations and their transport for a specified
coefficient family, independently of the weak-existence construction. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace LSV

/-- Borel coefficients of the exponential-price and factor equations.
The price fields are the two coefficients after choosing the factor-first
Brownian pair. -/
structure FactorFirstCoefficients where
  priceB : ℝ × (ℝ × ℝ) → ℝ
  priceU : ℝ × (ℝ × ℝ) → ℝ
  factorDrift : ℝ × ℝ → ℝ
  factorDiffusion : ℝ × ℝ → ℝ
  priceB_measurable : Measurable priceB
  priceU_measurable : Measurable priceU
  factorDrift_measurable : Measurable factorDrift
  factorDiffusion_measurable : Measurable factorDiffusion

/-- Progressivity of the coefficients evaluated along any adapted continuous
path. -/
theorem adapted_path_coefficient_progressive
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath T) (hX : StronglyAdapted ℱ (fun t w => X w t))
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) :
    IsStronglyProgressive ℱ (fun t w => f (t.val,X w t)) := by
  have hProg := hX.isStronglyProgressive_of_continuous (fun w => (X w).continuous)
  intro t
  exact (hf.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp
    measurable_fst)).prodMk (hProg t).measurable)).stronglyMeasurable

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The factor-first equations hold with genuine local Itô integrals on
the given basis. The coefficient record serves only as the time horizon
for the existing stochastic integral construction. -/
def HasSpecifiedFactorFirstEquations (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (c : FactorFirstCoefficients)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (B U : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  ∃ J K L : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
      (d.progressiveRealExtension hT (fun t ω => c.priceB (t.val, X ω t))) J ∧
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ U
      (d.progressiveRealExtension hT (fun t ω => c.priceU (t.val, X ω t))) K ∧
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
      (d.progressiveRealExtension hT (fun t ω => c.factorDiffusion (t.val, (X ω t).2))) L ∧
    ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      Real.exp (X ω t).1 = Real.exp (X ω ⟨0, le_rfl, hT⟩).1 + J ω t + K ω t ∧
      (X ω t).2 = (X ω ⟨0, le_rfl, hT⟩).2 +
        planarPathCoefficientIntegral (fun w => c.factorDrift (w.1, w.2.2)) d.T hT t (X ω) + L ω t

/-- The actual equations of the specified law transport through an adapted
law-preserving map that identifies the two Brownian drivers. -/
theorem HasSpecifiedFactorFirstEquations.pullback_on_basis
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] (c : FactorFirstCoefficients)
    (μ : Measure Ω₀) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration ν 𝒢 = 𝒢)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (B U : Icc (0 : ℝ) d.T → Ω₀ → ℝ)
    (hBa : StronglyAdapted ℱ B)
    (hUa : StronglyAdapted ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hSDE : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X B U)
    (π : Ω → Ω₀) (hπ : Measurable π) (hm : HasLaw π μ ν)
    (ha : ∀ t, Measurable[𝒢 t, ℱ t] π)
    (B' U' : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB' : FiniteHorizonBrownian d.T hT.le ν 𝒢 B')
    (hU' : FiniteHorizonBrownian d.T hT.le ν 𝒢 U')
    (hB'c : ∀ w, Continuous (B' · w)) (hU'c : ∀ w, Continuous (U' · w))
    (hBe : ∀ᵐ w ∂ν, ∀ t, B t (π w) = B' t w)
    (hUe : ∀ᵐ w ∂ν, ∀ t, U t (π w) = U' t w) :
    d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢 (X ∘ π) B' U' := by
  obtain ⟨J, K, L, hJ, hK, hL, hE⟩ := hSDE
  have hprog := adapted_path_coefficient_progressive ℱ X hXa
  have hj := hprog c.priceB c.priceB_measurable
  have hk := hprog c.priceU c.priceU_measurable
  have hf := hprog (fun w => c.factorDiffusion (w.1,w.2.2))
    (c.factorDiffusion_measurable.comp (measurable_fst.prodMk measurable_snd.snd))
  have hJ' := hJ.pullback (hT := hT) hBa hBc hj π hπ hm ha hcomplete B' hB' hB'c hBe
  have hK' := hK.pullback (hT := hT) hUa hUc hk π hπ hm ha hcomplete U' hU' hU'c hUe
  have hL' := hL.pullback (hT := hT) hBa hBc hf π hπ hm ha hcomplete B' hB' hB'c hBe
  rw [← hm.map_eq] at hE
  exact ⟨J ∘ π, K ∘ π, L ∘ π, hJ', hK', hL', ae_of_ae_map hm.aemeasurable hE⟩

/-- Transport the equations from the completed natural filtration of a state path. -/
theorem HasSpecifiedFactorFirstEquations.pullback
    {Ω : Type*} [MeasurableSpace Ω] (c : FactorFirstCoefficients)
    (μ : Measure (VectorPath d.T)) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration ν 𝒢 = 𝒢)
    (B U : Icc (0 : ℝ) d.T → VectorPath d.T → ℝ)
    (hBa : StronglyAdapted (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)) B)
    (hUa : StronglyAdapted (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)) U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hSDE : d.HasSpecifiedFactorFirstEquations hT.le c μ (relativeCompletedFiltration μ
      (planarNaturalPathFiltration d.T)) id B U)
    (π : Ω → VectorPath d.T) (hπ : Measurable π) (hm : HasLaw π μ ν)
    (ha : ∀ t, Measurable[𝒢 t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π)
    (B' U' : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB' : FiniteHorizonBrownian d.T hT.le ν 𝒢 B')
    (hU' : FiniteHorizonBrownian d.T hT.le ν 𝒢 U')
    (hB'c : ∀ w, Continuous (B' · w)) (hU'c : ∀ w, Continuous (U' · w))
    (hBe : ∀ᵐ w ∂ν, ∀ t, B t (π w) = B' t w)
    (hUe : ∀ᵐ w ∂ν, ∀ t, U t (π w) = U' t w) :
    d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢 π B' U' := by
  have hXa : StronglyAdapted (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T))
      (fun t (w : VectorPath d.T) => w t) := by
    intro t
    apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ _ t)
    exact Filtration.stronglyAdapted_natural
      (fun v => (by fun_prop : Continuous (fun p : VectorPath d.T => p v)).stronglyMeasurable) t
  exact HasSpecifiedFactorFirstEquations.pullback_on_basis (hT := hT) c μ ν 𝒢 hcomplete
    _ id hXa B U hBa hUa hBc hUc hSDE π hπ hm ha B' U' hB' hU' hB'c hU'c hBe hUe

end OriginalLSVCoefficientValues
end LSV
