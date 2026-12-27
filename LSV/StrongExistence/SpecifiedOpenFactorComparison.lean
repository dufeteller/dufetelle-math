/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstEquations
import LSV.StrongExistence.SpecifiedPositiveRealization

/-! Restricted comparison for genuine scalar factor equations. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

/-- Scalar factor uniqueness among genuine weak solutions that stay in
the domain, with the pathwise time integrability of the drift. -/
def ScalarFactorPathwiseUniqueForIntegrableDriftIn (d : OriginalLSVCoefficientValues)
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
      (∀ᵐ ω ∂μ, IntegrableOn
        (fun s => c.factorDrift (s,X ω (scalarTimeClamp d.T hT s))) (Ioc 0 d.T)) →
      (∀ᵐ ω ∂μ, IntegrableOn
        (fun s => c.factorDrift (s,Y ω (scalarTimeClamp d.T hT s))) (Ioc 0 d.T)) →
      (∀ᵐ ω ∂μ, ∀ t, X ω t = X ω ⟨0,le_rfl,hT⟩ + J ω t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, X ω (scalarTimeClamp d.T hT s))) →
      (∀ᵐ ω ∂μ, ∀ t, Y ω t = Y ω ⟨0,le_rfl,hT⟩ + K ω t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, Y ω (scalarTimeClamp d.T hT s))) →
      (∀ᵐ ω ∂μ, X ω ⟨0,le_rfl,hT⟩ = Y ω ⟨0,le_rfl,hT⟩) →
      (∀ᵐ ω ∂μ, ∀ t, X ω t ∈ domain ∧ Y ω t ∈ domain) →
      X =ᵐ[μ] Y

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : FactorFirstCoefficients}

/-- The compact price contraction uses scalar uniqueness only for genuine
factor solutions. -/
theorem specified_factor_first_pathwise_unique_with_integrable_drift
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c J)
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
    (hDx : d.HasIntegrableFactorDrift hT.le c.factorDrift μ X)
    (hDy : d.HasIntegrableFactorDrift hT.le c.factorDrift μ Y)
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
      hLx hLy hDx hDy hfx hfy (hinit.mono (fun _ hw => congrArg Prod.snd hw))
      (hPos)
    exact hh.mono (fun _ hw t => congrArg (fun u : C(Icc (0 : ℝ) d.T, ℝ) => u t) hw)
  obtain ⟨χ,hχ,hχm,hχe,hχX,hχY,hχK⟩ :=
    exists_open_factor_localizers hT.le μ ℱ X Y hXa hYa J hJ (hPos.mono (fun _ hw t => (hw t).1))
  exact hX.ae_eq_of_local_factor_sobolev (hT := hT) c M hM P hPrice μ ℱ hc X Y hXa hYa B U
    hB hU hBc hUc hBU hY hinit hfac q hq hMargX hMargY hp
    (factorDomainCompact J) hCoef hSob χ hχ hχm hχe hχX hχY hχK

end LSV.OriginalLSVCoefficientValues
