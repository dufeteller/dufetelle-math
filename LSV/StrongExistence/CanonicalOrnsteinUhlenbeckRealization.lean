/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalExponentialRealization
import LSV.StrongExistence.CanonicalPriceMarginal
import LSV.StrongExistence.CanonicalSobolevPriceDiagonal
import LSV.StrongExistence.FactorFirstOrnsteinUhlenbeck

/-! Strong realization of the selected canonical law with an OU factor. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes S}

/-- The selected canonical OU-factor law admits a nonanticipative realization
on a prescribed Brownian basis under the price hypotheses of Proposition
15.4. The path law, initial state and both Brownian inputs are retained. -/
theorem OriginalSDEPathLaw.ou_factor_first_realization
    (P : S.OriginalSDEPathLaw H) (κ θ σ : ℝ)
    (hb : ∀ t ∈ Icc 0 d.T, ∀ y, d.b (t,y) = κ * (θ - y))
    (hη : ∀ t ∈ Icc 0 d.T, ∀ y, d.eta (t,y) = σ)
    {p : ℝ} (hp : 1 < p) (hComparison : S.RealFactorPriceComparison S.priceMarginalDensity p)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0, le_rfl, hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZw₀ : ∀ᵐ w ∂ν, (Z w).2 ⟨0, le_rfl, hT.le⟩ = 0)
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) ν)
    (hZinit : HasLaw (fun w => (Z w).1) μ₀ ν)
    (hZincr : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t - (Z w).2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) ν)
    (hB : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).2)) :
    let μ : Measure (VectorPath d.T) := P.covarianceLaw.pathLaw
    ∃ U : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ), Measurable U ∧
      let I := fun (u : VectorPath d.T) => (u ⟨0, le_rfl, hT.le⟩, (P.B u).prodMk (U u))
      ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
        let π := G ∘ Z
        let 𝒢c := relativeCompletedFiltration ν 𝒢
        HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
        (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
        S.HasExponentialFactorFirstEquations ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro μ
  let q := S.priceMarginalDensity
  have hq : Measurable q := priceMarginalDensity_measurable
  have hMarg := (priceMarginalDensity_represents_price (S := S))
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (P.covarianceLaw.pathLaw : Measure (VectorPath d.T)))
  obtain ⟨U, hUm, hB', hU', _, hBU', hXlaw, hYlaw, hinput, hX, hY, hUμ, hvec, hsource⟩ :=
    P.exists_exponential_factor_first_coupling
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  let I := fun (u : VectorPath d.T) => (u t₀, (P.B u).prodMk (U u))
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hI₀ : Measurable[ℱ t₀] (fun w => (I w).1) := (P.stateAdapted t₀).measurable
  have hW (t) : Measurable[ℱ t] (fun w => (I w).2 t) :=
    (P.factorBrownian.stronglyAdapted t).measurable.prodMk (hUμ.stronglyAdapted t).measurable
  have hI : Measurable I := (ContinuousMap.measurable_eval _).prodMk
    (ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱ.le t) le_rfl))
  let R := duplicateLaw (μ.map I) (condDistrib id I μ)
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R duplicateLaw; infer_instance
  let 𝒢' := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
  let X := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.2.1
  let Y := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.2.2
  let B' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
  let U' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
  have hXa : StronglyAdapted 𝒢' (fun t w => X w t) := fun t =>
    ((P.stateAdapted t).measurable.comp (canonicalCoupling_projections_adapted μ I hI t).1).stronglyMeasurable
  have hYa : StronglyAdapted 𝒢' (fun t w => Y w t) := fun t =>
    ((P.stateAdapted t).measurable.comp (canonicalCoupling_projections_adapted μ I hI t).2).stronglyMeasurable
  have hinit : ∀ᵐ w ∂R, X w t₀ = Y w t₀ := hinput.mono (fun w hw =>
    (congrArg Prod.fst hw.1).trans (congrArg Prod.fst hw.2).symm)
  have hBc (w) : Continuous (B' · w) := continuous_fst.comp w.1.2.continuous
  have hUc (w) : Continuous (U' · w) := continuous_snd.comp w.1.2.continuous
  have hfac := hX.ou_factor_ae_eq R 𝒢' X Y B' U' hB' hBc hY
    (hinit.mono (fun _ hw => congrArg Prod.snd hw)) κ θ σ hb hη
  have hpriceMarg (W : CoupledVectorPaths (ℝ × ℝ) d.T → VectorPath d.T)
      (hWlaw : HasLaw W μ R) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
        R.map (fun w => (W w (scalarTimeClamp d.T hT.le t)).1) =
          volume.withDensity (fun x => q (t,x)) := by
    filter_upwards [hMarg, ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 d.T))]
      with t ht ht'
    let s := scalarTimeClamp d.T hT.le t
    have hs : s.val = t := scalarTimeClamp_value d.T hT.le t (Ioc_subset_Icc_self ht')
    have hv : Measurable (fun u : VectorPath d.T => u s) := ContinuousMap.measurable_eval _
    have hl := P.covarianceLaw.marginals s
    have hl' : μ.map (fun u : VectorPath d.T => u s) = (S.law t : Measure (ℝ × ℝ)) := by
      have hh := congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ))) hl
      rw [hs] at hh
      exact hh
    calc
      _ = (μ.map (fun u : VectorPath d.T => u s)).map Prod.fst := by
        rw [Measure.map_map measurable_fst hv, ← hWlaw.map_eq,
          AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp hv).aemeasurable hWlaw.aemeasurable]
        rfl
      _ = _ := hl' ▸ ht
  have hd : ∀ᵐ w ∂R, w.2.1 = w.2.2 :=
    hX.ae_eq_of_real_factor_sobolev H R 𝒢' (relativeCompletedFiltration_idempotent R _) X Y hXa hYa
      B' U' hB' hU' hBc hUc hBU' hY hinit hfac q hq (hpriceMarg X hXlaw) (hpriceMarg Y hYlaw) hp hComparison
  have hW₀ : ∀ᵐ w ∂μ, (I w).2 t₀ = 0 := by
    filter_upwards [P.factorBrownian.zero_ae, hUμ.zero_ae] with w h₁ h₂
    exact Prod.ext h₁ h₂
  have hIinit : IdentDistrib (fun w => (I w).1) (fun w => (Z w).1) μ ν :=
    ⟨(ContinuousMap.measurable_eval _).aemeasurable, hZinit.aemeasurable,
      (congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ))) P.covarianceLaw.initial).trans
        hZinit.map_eq.symm⟩
  have hIncr (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
      IdentDistrib (fun w => (I w).2 t - (I w).2 s) (fun w => (Z w).2 t - (Z w).2 s) μ ν := by
    have h₁ := (hvec s t hst).2
    have h₂ := hZincr s t hst
    exact ⟨h₁.aemeasurable, h₂.aemeasurable, h₁.map_eq.trans h₂.map_eq.symm⟩
  exact ⟨U, hUm, exponential_factor_first_realization_of_diagonal H μ I hI hI₀ hW hW₀
    (fun s t hst => (hvec s t hst).1) hsource hd ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hIinit hIncr hB hU⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
