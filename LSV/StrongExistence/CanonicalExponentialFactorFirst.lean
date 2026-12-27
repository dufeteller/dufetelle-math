/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalExponentialPriceIntegral
import LSV.StrongExistence.CanonicalFactorFirstNoise
import LSV.StrongExistence.FactorFirstPrice

/-! The two genuine price integrals in the factor-first coordinates. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- On the original witness, the centered exponential price is the sum of
the two actual factor-first price integrals. The factor keeps the original
integral against its original Brownian motion. -/
theorem OriginalSDEPathLaw.exists_factor_first_price_equations (P : C.OriginalSDEPathLaw H) :
    let μ : Measure (VectorPath d.T) := P.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let k := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) =>
      Real.exp (u t).1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, u t))
    let ρ := C.originalCorrelationProcess
    ∃ U J K : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ),
      Measurable U ∧ FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => U u t) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let X := fun u => (P.B u t - P.B u s, U u t - U u s)
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
          HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ) ∧
      Martingale (fun t u => P.B u t * U u t) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => P.B u t)
        (d.progressiveRealExtension hT.le (fun t u => k t u * ρ t u)) J ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => U u t)
        (d.progressiveRealExtension hT.le (fun t u => k t u * Real.sqrt (1 - (ρ t u)^2))) K ∧
      (∀ᵐ u ∂μ, ∀ t : Icc (0 : ℝ) d.T,
        Real.exp (u t).1 = Real.exp (u ⟨0, le_rfl, hT.le⟩).1 + J u t + K u t ∧
        (u t).2 = (u ⟨0, le_rfl, hT.le⟩).2 +
          planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le t u + P.factorIntegral u t) ∧
      ∃ Jlog Klog : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ),
        d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => P.B u t)
          (d.progressiveRealExtension hT.le (fun t u =>
            Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val,u t)) * ρ t u)) Jlog ∧
        d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => U u t)
          (d.progressiveRealExtension hT.le (fun t u =>
            Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val,u t)) *
              Real.sqrt (1 - (ρ t u)^2))) Klog ∧
        (∀ᵐ u ∂μ, ∀ t, P.priceIntegral u t = Jlog u t + Klog u t) := by
  intro μ ℱ k ρ
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (P.covarianceLaw.pathLaw : Measure (VectorPath d.T)))
  have hcomplete : relativeCompletedFiltration μ ℱ = ℱ :=
    relativeCompletedFiltration_idempotent μ _
  have hp (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) :
      IsStronglyProgressive ℱ (fun t (u : VectorPath d.T) => f (t.val, u t)) := by
    intro t
    exact (planarPathCoefficient_progressive d.T f hf t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hk : IsStronglyProgressive ℱ k :=
    hp _ (measurable_snd.fst.exp.mul (C.effectiveVariance_measurable H).sqrt)
  have hρ : IsStronglyProgressive ℱ ρ := hp _ d.rho_measurable
  have hρb (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) : |ρ t u| ≤ 1 :=
    (d.rho_bound t.val t.property (u t).1 (u t).2).trans d.rhoStar_lt_one.le
  obtain ⟨S, hSI, hS⟩ := P.exponential_price_ito
  obtain ⟨U, hUm, hU, hBU, hWU, hX⟩ := P.exists_factor_first_noise
  obtain ⟨J, K, hJ, hK, he⟩ := d.exists_factor_first_price_integrals hT μ ℱ hcomplete
    (fun t u => P.W u t) (fun t u => P.B u t) (fun t u => U u t) k ρ
    P.priceBrownian P.factorBrownian hU (fun u => (P.W u).continuous)
    (fun u => (P.B u).continuous) (fun u => (U u).continuous) hk hρ hρb
    P.correlation hWU hBU S hSI
  let kLog := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) =>
    Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val,u t))
  obtain ⟨Jlog,Klog,hJlog,hKlog,hlog⟩ := d.exists_factor_first_price_integrals hT μ ℱ hcomplete
    (fun t u => P.W u t) (fun t u => P.B u t) (fun t u => U u t) kLog ρ
    P.priceBrownian P.factorBrownian hU (fun u => (P.W u).continuous)
    (fun u => (P.B u).continuous) (fun u => (U u).continuous)
    (hp _ (C.effectiveVariance_measurable H).sqrt) hρ hρb
    P.correlation hWU hBU P.priceIntegral P.priceIto
  refine ⟨U,J,K,hUm,hU,hX,hBU,hJ,hK,?_,Jlog,Klog,hJlog,hKlog,hlog⟩
  filter_upwards [P.equations, he] with u hu heu
  intro t
  exact ⟨by linarith only [hS u t, heu t], (hu t).2⟩

theorem OriginalSDEPathLaw.exists_exponential_factor_first_sde (P : C.OriginalSDEPathLaw H) :
    let μ : Measure (VectorPath d.T) := P.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let k := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) =>
      Real.exp (u t).1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, u t))
    let ρ := C.originalCorrelationProcess
    ∃ U J K : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ),
      Measurable U ∧ FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => U u t) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let X := fun u => (P.B u t - P.B u s, U u t - U u s)
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
          HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ) ∧
      Martingale (fun t u => P.B u t * U u t) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => P.B u t)
        (d.progressiveRealExtension hT.le (fun t u => k t u * ρ t u)) J ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => U u t)
        (d.progressiveRealExtension hT.le (fun t u => k t u * Real.sqrt (1 - (ρ t u)^2))) K ∧
      ∀ᵐ u ∂μ, ∀ t : Icc (0 : ℝ) d.T,
        Real.exp (u t).1 = Real.exp (u ⟨0, le_rfl, hT.le⟩).1 + J u t + K u t ∧
        (u t).2 = (u ⟨0, le_rfl, hT.le⟩).2 +
          planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le t u + P.factorIntegral u t := by
  obtain ⟨U,J,K,hUm,hU,hX,hBU,hJ,hK,hEq,_⟩ := P.exists_factor_first_price_equations
  exact ⟨U,J,K,hUm,hU,hX,hBU,hJ,hK,hEq⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
