/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedFactorFirstRealization
import LSV.StrongExistence.SpecifiedPositivePriceComparison
import LSV.StrongExistence.OpenFactorLocalization

/-! The positive-factor strong realization from the selected weak law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

/-- Input to the realization theorem. The weak law already supplies its
Brownian pair and the genuine factor-first equations. No derivative or
density is supplied here; the prescribed marginal and its inverse-root
budget are separate, because both concern this particular law. -/
structure SpecifiedCanonicalFactorFirstWeakLaw (d : OriginalLSVCoefficientValues)
    (hT : 0 ≤ d.T) (c : FactorFirstCoefficients) where
  pathLaw : ProbabilityMeasure (VectorPath d.T)
  noise : VectorPath d.T → VectorPath d.T
  noise_measurable : Measurable noise
  brownianB : FiniteHorizonBrownian d.T hT pathLaw
    (relativeCompletedFiltration pathLaw (planarNaturalPathFiltration d.T)) (fun t w => (noise w t).1)
  brownianU : FiniteHorizonBrownian d.T hT pathLaw
    (relativeCompletedFiltration pathLaw (planarNaturalPathFiltration d.T)) (fun t w => (noise w t).2)
  increment_independent : ∀ s t, s ≤ t →
    Indep (relativeCompletedFiltration pathLaw (planarNaturalPathFiltration d.T) s)
      (MeasurableSpace.comap (fun w => noise w t - noise w s) inferInstance) pathLaw
  increment_law : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
    let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
    HasLaw (fun w => noise w t - noise w s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) pathLaw
  equations : d.HasSpecifiedFactorFirstEquations hT c pathLaw
    (relativeCompletedFiltration pathLaw (planarNaturalPathFiltration d.T)) id
    (fun t w => (noise w t).1) (fun t w => (noise w t).2)

/-- The uniqueness hypothesis of Proposition 15.4, stated for positive
scalar solutions in the stochastic integral framework of the library. -/
def ScalarFactorPathwiseUniqueIn (d : OriginalLSVCoefficientValues)
    (hT : 0 ≤ d.T) (c : FactorFirstCoefficients) (domain : Set ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)),
    relativeCompletedFiltration μ ℱ = ℱ →
    ∀ (B : Icc (0 : ℝ) d.T → Ω → ℝ),
      FiniteHorizonBrownian d.T hT μ ℱ B → (∀ ω, Continuous (B · ω)) →
    ∀ (X Y J K : Ω → C(Icc (0 : ℝ) d.T, ℝ)),
      StronglyAdapted ℱ (fun t ω => X ω t) → StronglyAdapted ℱ (fun t ω => Y ω t) →
      d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
        (d.progressiveRealExtension hT (fun t ω => c.factorDiffusion (t.val, X ω t))) J →
      d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
        (d.progressiveRealExtension hT (fun t ω => c.factorDiffusion (t.val, Y ω t))) K →
      (∀ᵐ ω ∂μ, ∀ t, X ω t = X ω ⟨0,le_rfl,hT⟩ + J ω t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, X ω (scalarTimeClamp d.T hT s))) →
      (∀ᵐ ω ∂μ, ∀ t, Y ω t = Y ω ⟨0,le_rfl,hT⟩ + K ω t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, Y ω (scalarTimeClamp d.T hT s))) →
      (∀ᵐ ω ∂μ, X ω ⟨0,le_rfl,hT⟩ = Y ω ⟨0,le_rfl,hT⟩) →
      (∀ᵐ ω ∂μ, ∀ t, X ω t ∈ domain ∧ Y ω t ∈ domain) →
      X =ᵐ[μ] Y

/-- The uniqueness hypothesis of Proposition 15.4, stated for positive
scalar solutions in the stochastic integral framework of the library. -/
def PositiveScalarFactorPathwiseUnique (d : OriginalLSVCoefficientValues)
    (hT : 0 ≤ d.T) (c : FactorFirstCoefficients) : Prop :=
  d.ScalarFactorPathwiseUniqueIn hT c (Ioi 0)

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : FactorFirstCoefficients}

/-- Pathwise uniqueness for the calibrated coefficient with its fixed
conditional moment, among solutions with the prescribed price marginal. -/
theorem specified_factor_first_pathwise_unique_on_open_factor
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueIn hT.le c J)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z))
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    {p : ℝ} (hp : 1 < p)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact J R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T M q p)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t w => X w t)) (hYa : StronglyAdapted ℱ (fun t w => Y w t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hBU : Martingale (fun t w => B t w*U t w) ℱ μ)
    (hX : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X B U)
    (hY : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ Y B U)
    (hinit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = Y w ⟨0,le_rfl,hT.le⟩)
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ J ∧ (Y w t).2 ∈ J)
    (hMargX : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    (hMargY : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun w => (Y w (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x))) :
    X =ᵐ[μ] Y := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hfac : ∀ᵐ w ∂μ, ∀ t, (X w t).2 = (Y w t).2 := by
    let Xf := fun w => (⟨fun t => (X w t).2, continuous_snd.comp (X w).continuous⟩ :
      C(Icc (0 : ℝ) d.T, ℝ))
    let Yf := fun w => (⟨fun t => (Y w t).2, continuous_snd.comp (Y w).continuous⟩ :
      C(Icc (0 : ℝ) d.T, ℝ))
    obtain ⟨Jx,Kx,Lx,_,_,hLx,hEx⟩ := hX
    obtain ⟨Jy,Ky,Ly,_,_,hLy,hEy⟩ := hY
    have hfx := hEx.mono (fun w hw t => by
      have hh := (hw t).2
      unfold planarPathCoefficientIntegral at hh
      change Xf w t = Xf w t₀ + Lx w t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, Xf w (scalarTimeClamp d.T hT.le s))
      dsimp only [Xf, ContinuousMap.coe_mk]
      rw [hh]
      ring)
    have hfy := hEy.mono (fun w hw t => by
      have hh := (hw t).2
      unfold planarPathCoefficientIntegral at hh
      change Yf w t = Yf w t₀ + Ly w t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, Yf w (scalarTimeClamp d.T hT.le s))
      dsimp only [Yf, ContinuousMap.coe_mk]
      rw [hh]
      ring)
    have hh := huniq μ ℱ hc B hB hBc Xf Yf Lx Ly (fun t => (hXa t).snd) (fun t => (hYa t).snd)
      hLx hLy hfx hfy (hinit.mono (fun _ hw => congrArg Prod.snd hw))
      (hPos)
    exact hh.mono (fun _ hw t => congrArg (fun u : C(Icc (0 : ℝ) d.T, ℝ) => u t) hw)
  obtain ⟨χ,hχ,hχm,hχe,hχX,hχY,hχK⟩ :=
    exists_open_factor_localizers hT.le μ ℱ X Y hXa hYa J hJ (hPos.mono (fun _ hw t => (hw t).1))
  exact hX.ae_eq_of_local_factor_sobolev (hT := hT) c M hM P hPrice μ ℱ hc X Y hXa hYa B U
    hB hU hBc hUc hBU hY hinit hfac q hq hMargX hMargY hp
    (factorDomainCompact J) hCoef hSob χ hχ hχm hχe hχX hχY hχK

/-- The specified canonical weak law on an open factor domain admits a strong
realization under the local price conditions and scalar uniqueness.
The conditional coupling preserves the entire path law and its inputs. -/
theorem SpecifiedCanonicalFactorFirstWeakLaw.realization_on_open_factor
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c)
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueIn hT.le c J)
    (hPos : ∀ᵐ w ∂(S.pathLaw : Measure (VectorPath d.T)), ∀ t, (w t).2 ∈ J)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z))
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      (S.pathLaw : Measure (VectorPath d.T)).map (fun (w : VectorPath d.T) => (w (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact J R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T M q p)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZw₀ : ∀ᵐ w ∂ν, (Z w).2 ⟨0,le_rfl,hT.le⟩ = 0)
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w : VectorPath d.T => w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) S.pathLaw ν)
    (hZincr : ∀ s t, s ≤ t → IdentDistrib (fun w => S.noise w t - S.noise w s)
      (fun w => (Z w).2 t - (Z w).2 s) S.pathLaw ν)
    (hB : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).2)) :
    let μ : Measure (VectorPath d.T) := S.pathLaw
    let I := fun (u : VectorPath d.T) => (u ⟨0,le_rfl,hT.le⟩, S.noise u)
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro μ I
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (S.pathLaw : Measure (VectorPath d.T)))
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hI : Measurable I := (ContinuousMap.measurable_eval _).prodMk S.noise_measurable
  have ha (t : Icc (0 : ℝ) d.T) : Measurable[ℱ t] (fun w : VectorPath d.T => w t) := by
    have hh : Measurable[planarNaturalPathFiltration d.T t] (fun w : VectorPath d.T => w t) := by
      rw [planarNaturalPathFiltration_eq_comap]
      simpa only [Function.comp_def, planarStoppedPath_apply, min_self] using
        (ContinuousMap.measurable_eval t).comp (comap_measurable (planarStoppedPath t))
    exact hh.mono (le_relativeCompletedFiltration μ _ t) le_rfl
  have hW (t) : Measurable[ℱ t] (fun w => (I w).2 t) :=
    (S.brownianB.stronglyAdapted t).measurable.prodMk (S.brownianU.stronglyAdapted t).measurable
  let R := duplicateLaw (μ.map I) (condDistrib id I μ)
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R duplicateLaw; infer_instance
  let 𝒢' := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
  let X := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.2.1
  let Y := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.2.2
  let B' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
  let U' := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
  obtain ⟨hB',hU',hBU',hXL,hYL,hinputs,hX,hY⟩ := specified_factor_first_coupling (hT := hT)
    c μ S.noise S.noise_measurable S.brownianB S.brownianU S.increment_independent S.increment_law S.equations
  have hc : relativeCompletedFiltration R 𝒢' = 𝒢' := relativeCompletedFiltration_idempotent R _
  have hXa : StronglyAdapted 𝒢' (fun t w => X w t) := fun t =>
    ((ha t).comp (canonicalCoupling_projections_adapted μ I hI t).1).stronglyMeasurable
  have hYa : StronglyAdapted 𝒢' (fun t w => Y w t) := fun t =>
    ((ha t).comp (canonicalCoupling_projections_adapted μ I hI t).2).stronglyMeasurable
  have hinit : ∀ᵐ w ∂R, X w t₀ = Y w t₀ := hinputs.mono (fun w hw =>
    (congrArg Prod.fst hw.1).trans (congrArg Prod.fst hw.2).symm)
  have hBc (w) : Continuous (B' · w) := continuous_fst.comp w.1.2.continuous
  have hUc (w) : Continuous (U' · w) := continuous_snd.comp w.1.2.continuous
  have hPosMap (π : CoupledVectorPaths (ℝ × ℝ) d.T → VectorPath d.T) (hl : HasLaw π μ R) :
      ∀ᵐ w ∂R, ∀ t, (π w t).2 ∈ J := by
    apply ae_of_ae_map (p := fun v : VectorPath d.T => ∀ t, (v t).2 ∈ J) hl.aemeasurable
    rw [hl.map_eq]
    exact hPos
  have hPosX := hPosMap X hXL
  have hPosY := hPosMap Y hYL
  have hmarg (π : CoupledVectorPaths (ℝ × ℝ) d.T → VectorPath d.T) (hπ : Measurable π)
      (hL : HasLaw π μ R) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
        R.map (fun w => (π w (scalarTimeClamp d.T hT.le t)).1) =
          volume.withDensity (fun x => q (t,x)) := by
    filter_upwards [hMarg] with t ht
    let f := fun w : VectorPath d.T => (w (scalarTimeClamp d.T hT.le t)).1
    have hf : Measurable f := measurable_fst.comp (ContinuousMap.measurable_eval _)
    change R.map (f ∘ π) = _
    rw [← Measure.map_map hf hπ, hL.map_eq]
    exact ht
  have hd : ∀ᵐ w ∂R, w.2.1 = w.2.2 :=
    specified_factor_first_pathwise_unique_on_open_factor (hT := hT) (c := c) J hJ huniq M hM P
      hPrice q hq hp hCoef hSob R 𝒢' hc X Y hXa hYa B' U' hB' hU' hBc hUc hBU' hX hY hinit
      ((hPosX.and hPosY).mono (fun _ hw t => ⟨hw.1 t,hw.2 t⟩))
      (hmarg X (measurable_fst.comp measurable_snd) hXL)
      (hmarg Y (measurable_snd.comp measurable_snd) hYL)
  have hW₀ : ∀ᵐ w ∂μ, (I w).2 t₀ = 0 := by
    filter_upwards [S.brownianB.zero_ae,S.brownianU.zero_ae] with w hx hy
    exact Prod.ext hx hy
  exact specified_factor_first_realization_of_diagonal (hT := hT) c μ I hI (ha t₀) hW hW₀
    S.increment_independent S.equations hd ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU

/-- The specified canonical weak law with positive factor admits a strong
realization under the local price conditions and positive scalar uniqueness.
The conditional coupling preserves the entire path law and its inputs. -/
theorem SpecifiedCanonicalFactorFirstWeakLaw.positive_realization
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c)
    (huniq : d.PositiveScalarFactorPathwiseUnique hT.le c)
    (hPos : ∀ᵐ w ∂(S.pathLaw : Measure (VectorPath d.T)), ∀ t, 0 < (w t).2)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z))
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      (S.pathLaw : Measure (VectorPath d.T)).map (fun (w : VectorPath d.T) => (w (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p) (hComparison : PositivePriceComparison d.T M q P p)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZw₀ : ∀ᵐ w ∂ν, (Z w).2 ⟨0,le_rfl,hT.le⟩ = 0)
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w : VectorPath d.T => w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) S.pathLaw ν)
    (hZincr : ∀ s t, s ≤ t → IdentDistrib (fun w => S.noise w t - S.noise w s)
      (fun w => (Z w).2 t - (Z w).2 s) S.pathLaw ν)
    (hB : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢)
      (fun t w => ((Z w).2 t).2)) :
    let μ : Measure (VectorPath d.T) := S.pathLaw
    let I := fun (u : VectorPath d.T) => (u ⟨0,le_rfl,hT.le⟩, S.noise u)
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  apply S.realization_on_open_factor (hT := hT) (Ioi 0) isOpen_Ioi huniq hPos M hM P hPrice
    q hq hMarg hp _ hComparison.sobolev ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU
  intro R hR
  obtain ⟨C,L,hC,hL,hcoef⟩ := hComparison.coefficients R hR
  exact ⟨C,L,hC,hL,hcoef.mono (fun _ ht x hx y hy z hz =>
    ht x hx y hy z (factorDomainCompact_positive_subset hR hz))⟩

end LSV.OriginalLSVCoefficientValues
