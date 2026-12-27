/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalGlobalSDE
import LSV.StrongExistence.FactorFirstRotation

/-! Factor-first noises on a specified original canonical SDE law. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- Build the rotated noises on the specified weak witness, retaining the
original paths, initial state, factor driver, and probability measure. -/
theorem OriginalSDEPathLaw.exists_factor_first_noise (P : C.OriginalSDEPathLaw H) :
    let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    ∃ U : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ), Measurable U ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => U u t) ∧
      Martingale (fun t u => P.B u t * U u t) ℱ μ ∧
      Martingale (fun t u => P.W u t * U u t - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le
          (fun t u => Real.sqrt (1 - (C.originalCorrelationProcess t u)^2))) t u) ℱ μ ∧
      ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let X := fun u => (P.B u t - P.B u s, U u t - U u s)
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
          HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ := by
  intro μ ℱ
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (P.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
  have hρ : IsStronglyProgressive ℱ C.originalCorrelationProcess := by
    intro t
    exact (C.originalCorrelationProcess_progressive t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hb (t : Icc (0 : ℝ) d.T) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
      |C.originalCorrelationProcess t u| ≤ d.rhoStar :=
    d.rho_bound t.val t.property (u t).1 (u t).2
  obtain ⟨A, D, hA, hD, -, -, hU, hBU, hWU, hX⟩ :=
    d.exists_factor_first_rotation hT μ ℱ (fun t u => P.W u t) (fun t u => P.B u t)
      C.originalCorrelationProcess P.priceBrownian P.factorBrownian
      (fun u => (P.W u).continuous) (fun u => (P.B u).continuous)
      hρ d.rhoStar d.rhoStar_nonneg d.rhoStar_lt_one hb P.correlation
      (relativeCompletedFiltration_idempotent μ (planarNaturalPathFiltration d.T))
  exact ⟨fun u => A u + D u, hA.add hD, hU, hBU, hWU, hX⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
