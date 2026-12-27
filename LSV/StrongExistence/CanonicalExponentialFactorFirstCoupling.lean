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

/-! The two conditional copies satisfy the exponential-price equations
with the same drivers and their zero mixed compensator. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- The factor-first equations for a given curve, paths and drivers. Each
integral is a continuous local Itô integral in the specified filtration. -/
def HasExponentialFactorFirstEquations (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (B U : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  let k := fun (t : Icc (0 : ℝ) d.T) ω =>
    Real.exp (X ω t).1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, X ω t))
  let ρ := fun (t : Icc (0 : ℝ) d.T) ω => d.rho (t.val, X ω t)
  ∃ J K L : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le (fun t ω => k t ω * ρ t ω)) J ∧
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U
      (d.progressiveRealExtension hT.le (fun t ω => k t ω * Real.sqrt (1 - (ρ t ω)^2))) K ∧
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le (fun t ω => d.eta (t.val, (X ω t).2))) L ∧
    ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      Real.exp (X ω t).1 = Real.exp (X ω ⟨0, le_rfl, hT.le⟩).1 + J ω t + K ω t ∧
      (X ω t).2 = (X ω ⟨0, le_rfl, hT.le⟩).2 +
        planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le t (X ω) + L ω t

/-- The factor-first equations of a canonical path law are preserved on an
adapted basis with that law and the prescribed Brownian drivers. -/
theorem HasExponentialFactorFirstEquations.pullback
    {Ω : Type*} [MeasurableSpace Ω] (H : WholeSpaceGeneratorFluxes C)
    (μ : Measure (VectorPath d.T)) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration ν 𝒢 = 𝒢)
    (B U : Icc (0 : ℝ) d.T → VectorPath d.T → ℝ)
    (hBa : StronglyAdapted (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)) B)
    (hUa : StronglyAdapted (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)) U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hSDE : C.HasExponentialFactorFirstEquations μ (relativeCompletedFiltration μ
      (planarNaturalPathFiltration d.T)) id B U)
    (π : Ω → VectorPath d.T) (hπ : Measurable π) (hm : HasLaw π μ ν)
    (ha : ∀ t, Measurable[𝒢 t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π)
    (B' U' : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB' : FiniteHorizonBrownian d.T hT.le ν 𝒢 B')
    (hU' : FiniteHorizonBrownian d.T hT.le ν 𝒢 U')
    (hB'c : ∀ w, Continuous (B' · w)) (hU'c : ∀ w, Continuous (U' · w))
    (hBe : ∀ᵐ w ∂ν, ∀ t, B t (π w) = B' t w)
    (hUe : ∀ᵐ w ∂ν, ∀ t, U t (π w) = U' t w) :
    C.HasExponentialFactorFirstEquations ν 𝒢 π B' U' := by
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  obtain ⟨J, K, L, hJ, hK, hL, hE⟩ := hSDE
  let k := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) =>
    Real.exp (u t).1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, u t))
  let q := C.originalCorrelationProcess
  let f := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) => d.eta (t.val, (u t).2)
  have hprog (c : ℝ × (ℝ × ℝ) → ℝ) (hc : Measurable c) :
      IsStronglyProgressive ℱ (fun t u => c (t.val, u t)) := by
    intro t
    exact (planarPathCoefficient_progressive d.T c hc t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hk : IsStronglyProgressive ℱ k :=
    hprog _ (measurable_snd.fst.exp.mul (C.effectiveVariance_measurable H).sqrt)
  have hq : IsStronglyProgressive ℱ q := hprog _ d.rho_measurable
  have hf : IsStronglyProgressive ℱ f :=
    hprog _ (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd))
  have hj : IsStronglyProgressive ℱ (fun t u => k t u * q t u) := fun t => (hk t).mul (hq t)
  have hk' : IsStronglyProgressive ℱ (fun t u => k t u * Real.sqrt (1 - (q t u)^2)) := by
    intro t
    have hg : Measurable (fun x : ℝ => Real.sqrt (1 - x^2)) := by fun_prop
    exact (hk t).mul (hg.comp (hq t).measurable).stronglyMeasurable
  have hJ' := hJ.pullback (hT := hT) hBa hBc hj π hπ hm ha hcomplete B' hB' hB'c hBe
  have hK' := hK.pullback (hT := hT) hUa hUc hk' π hπ hm ha hcomplete U' hU' hU'c hUe
  have hL' := hL.pullback (hT := hT) hBa hBc hf π hπ hm ha hcomplete B' hB' hB'c hBe
  rw [← hm.map_eq] at hE
  exact ⟨J ∘ π, K ∘ π, L ∘ π, hJ', hK', hL', ae_of_ae_map hm.aemeasurable hE⟩

/-- The conditional coupling of a specified canonical weak law contains two
solutions of the same factor-first equations. Both original laws and the
identical initial state and inputs are retained. -/
theorem OriginalSDEPathLaw.exists_exponential_factor_first_coupling (P : C.OriginalSDEPathLaw H) :
    let μ : Measure (VectorPath d.T) := P.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    ∃ U : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ), Measurable U ∧
      let I := fun (u : VectorPath d.T) => (u ⟨0, le_rfl, hT.le⟩, (P.B u).prodMk (U u))
      let R := duplicateLaw (μ.map I) (condDistrib id I μ)
      let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
      let B' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
      let U' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
      FiniteHorizonBrownian d.T hT.le R 𝒢 B' ∧ FiniteHorizonBrownian d.T hT.le R 𝒢 U' ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (𝒢 s) (MeasurableSpace.comap (fun w => w.1.2 t - w.1.2 s) inferInstance) R ∧
        HasLaw (fun w => w.1.2 t - w.1.2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) R) ∧
      Martingale (fun t w => B' t w * U' t w) 𝒢 R ∧
      HasLaw (fun w => w.2.1) μ R ∧ HasLaw (fun w => w.2.2) μ R ∧
      (∀ᵐ w ∂R, I w.2.1 = w.1 ∧ I w.2.2 = w.1) ∧
      C.HasExponentialFactorFirstEquations R 𝒢 (fun w => w.2.1) B' U' ∧
      C.HasExponentialFactorFirstEquations R 𝒢 (fun w => w.2.2) B' U' ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => U u t) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap (fun u => (I u).2 t - (I u).2 s) inferInstance) μ ∧
        HasLaw (fun u => (I u).2 t - (I u).2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ) ∧
      C.HasExponentialFactorFirstEquations μ ℱ id (fun t u => P.B u t) (fun t u => U u t) := by
  intro μ ℱ
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (P.covarianceLaw.pathLaw : Measure (VectorPath d.T)))
  obtain ⟨U, J, K, hUm, hU, hX, -, hJ, hK, hE⟩ := P.exists_exponential_factor_first_sde
  let I := fun (u : VectorPath d.T) => (u ⟨0, le_rfl, hT.le⟩, (P.B u).prodMk (U u))
  have hI : Measurable I := by
    refine (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_iff_eval.2 ?_)
    intro t
    exact (((P.factorBrownian.stronglyAdapted t).mono (ℱ.le t)).measurable).prodMk
      (((hU.stronglyAdapted t).mono (ℱ.le t)).measurable)
  let R := duplicateLaw (μ.map I) (condDistrib id I μ)
  let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by
    unfold R duplicateLaw
    infer_instance
  have hcomplete : relativeCompletedFiltration R 𝒢 = 𝒢 :=
    relativeCompletedFiltration_idempotent R _
  let B' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
  let U' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
  obtain ⟨hB', hU', hvector, hnoise⟩ :=
    canonicalCoupling_common_brownian hT.le μ I hI
      (P.stateAdapted ⟨0, le_rfl, hT.le⟩).measurable P.factorBrownian hU
      (fun s t hst => (hX s t hst).1)
  have hjoint (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
      let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      Indep (𝒢 s) (MeasurableSpace.comap (fun w : CoupledVectorPaths (ℝ × ℝ) d.T =>
        w.1.2 t - w.1.2 s) inferInstance) R ∧
      HasLaw (fun w => w.1.2 t - w.1.2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) R :=
    ⟨hvector s t hst, canonicalCoupling_common_increment_hasLaw μ I hI s t _ (hX s t hst).2⟩
  have hBU : Martingale (fun t w => B' t w * U' t w) 𝒢 R :=
    brownian_product_martingale_of_vector_increments R 𝒢 B' U' hB' hU' hjoint
  obtain ⟨hl, hr, -⟩ := canonical_duplicate_projections μ I hI
  have hp (t : Icc (0 : ℝ) d.T) := canonicalCoupling_projections_adapted μ I hI t
  have hsource : C.HasExponentialFactorFirstEquations μ ℱ id (fun t u => P.B u t) (fun t u => U u t) :=
    ⟨J, K, P.factorIntegral, hJ, hK, P.factorIto, hE⟩
  have hcopy (π : CoupledVectorPaths (ℝ × ℝ) d.T → VectorPath d.T) (hπ : Measurable π)
      (hm : HasLaw π μ R) (ha : ∀ t, Measurable[𝒢 t, ℱ t] π)
      (he : ∀ᵐ w ∂R, I (π w) = w.1) : C.HasExponentialFactorFirstEquations R 𝒢 π B' U' := by
    have hBe : ∀ᵐ w ∂R, ∀ t, P.B (π w) t = B' t w := he.mono (fun w hw t =>
      congrArg (fun p : (ℝ × ℝ) × VectorPath d.T => (p.2 t).1) hw)
    have hUe : ∀ᵐ w ∂R, ∀ t, U (π w) t = U' t w := he.mono (fun w hw t =>
      congrArg (fun p : (ℝ × ℝ) × VectorPath d.T => (p.2 t).2) hw)
    have hBc (w) : Continuous (B' · w) := continuous_fst.comp w.1.2.continuous
    have hUc (w) : Continuous (U' · w) := continuous_snd.comp w.1.2.continuous
    exact HasExponentialFactorFirstEquations.pullback H μ R 𝒢 hcomplete (fun t u => P.B u t)
      (fun t u => U u t) P.factorBrownian.stronglyAdapted hU.stronglyAdapted
      (fun u => (P.B u).continuous) (fun u => (U u).continuous) hsource π hπ hm ha
      B' U' hB' hU' hBc hUc hBe hUe
  exact ⟨U, hUm, hB', hU', hjoint, hBU, hl, hr, hnoise,
    hcopy (fun w => w.2.1) (measurable_fst.comp measurable_snd) hl (fun t => (hp t).1)
      (hnoise.mono (fun _ h => h.1)),
    hcopy (fun w => w.2.2) (measurable_snd.comp measurable_snd) hr (fun t => (hp t).2)
      (hnoise.mono (fun _ h => h.2)), hU, hX, hsource⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
