/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalFactorFirstNoise
import LSV.StrongExistence.FactorFirstPrice

/-! The two factor-first SDE equations on the specified original path law. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- The original canonical witness satisfies the factor-first equations with
the same initial state, factor integral, density and conditional moment.
The two price integrals are actual local Itô integrals on this space. -/
theorem OriginalSDEPathLaw.exists_factor_first_sde (P : C.OriginalSDEPathLaw H) :
    let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let k := fun (t : Icc (0 : ℝ) d.T) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) =>
      Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, u t))
    let ρ := C.originalCorrelationProcess
    ∃ U J K : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ),
      Measurable U ∧ FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => U u t) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let X := fun u => (P.B u t - P.B u s, U u t - U u s)
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
          HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ) ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => P.B u t)
        (d.progressiveRealExtension hT.le (fun t u => k t u * ρ t u)) J ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => U u t)
        (d.progressiveRealExtension hT.le (fun t u => k t u * Real.sqrt (1 - (ρ t u)^2))) K ∧
      ∀ᵐ u ∂μ, ∀ t : Icc (0 : ℝ) d.T,
        (u t).1 = (u ⟨0, le_rfl, hT.le⟩).1 -
          planarPathCoefficientIntegral (d.wholeSpaceEffectiveVariance C.density)
            d.T hT.le t u / 2 + J u t + K u t ∧
        (u t).2 = (u ⟨0, le_rfl, hT.le⟩).2 +
          planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le t u + P.factorIntegral u t := by
  intro μ ℱ k ρ
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (P.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
  have hcomplete : relativeCompletedFiltration μ ℱ = ℱ :=
    relativeCompletedFiltration_idempotent μ (planarNaturalPathFiltration d.T)
  have hk : IsStronglyProgressive ℱ k := by
    intro t
    have hh := planarPathCoefficient_progressive d.T _ (C.effectiveVariance_measurable H).sqrt
    exact (hh t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hρ : IsStronglyProgressive ℱ ρ := by
    intro t
    exact (C.originalCorrelationProcess_progressive t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hρb (t : Icc (0 : ℝ) d.T) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
      |ρ t u| ≤ 1 :=
    (d.rho_bound t.val t.property (u t).1 (u t).2).trans d.rhoStar_lt_one.le
  obtain ⟨U, hUm, hU, hBU, hWU, hX⟩ := P.exists_factor_first_noise
  obtain ⟨J, K, hJ, hK, he⟩ := d.exists_factor_first_price_integrals hT μ ℱ hcomplete
    (fun t u => P.W u t) (fun t u => P.B u t) (fun t u => U u t) k ρ
    P.priceBrownian P.factorBrownian hU (fun u => (P.W u).continuous)
    (fun u => (P.B u).continuous) (fun u => (U u).continuous) hk hρ hρb
    P.correlation hWU hBU P.priceIntegral P.priceIto
  refine ⟨U, J, K, hUm, hU, hX, hJ, hK, ?_⟩
  filter_upwards [P.equations, he] with u hu heu
  intro t
  exact ⟨by linarith only [(hu t).1, heu t], (hu t).2⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
