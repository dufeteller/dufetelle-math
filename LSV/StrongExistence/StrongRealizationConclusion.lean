/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedPositiveRealization

/-! The conclusion of the strong realization theorem for a fixed canonical law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : FactorFirstCoefficients}

/-- The fixed canonical law has a strong realization on each compatible
basis with the given initial input and Brownian drivers. -/
def SpecifiedCanonicalFactorFirstWeakLaw.HasStrongRealization
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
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
      (fun t w => ((Z w).2 t).2)),
    let μ : Measure (VectorPath d.T) := S.pathLaw
    let I := fun (u : VectorPath d.T) => (u ⟨0,le_rfl,hT.le⟩, S.noise u)
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t] π) ∧
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2)

/-- Uniqueness for the coefficient of the selected law, among
solutions with its price marginals and the same Brownian inputs. -/
def SpecifiedCanonicalFactorFirstWeakLaw.HasPathwiseUniquenessIn
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c) (J : Set ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1) = (S.pathLaw : Measure (VectorPath d.T)).map
        (fun w : VectorPath d.T => (w (scalarTimeClamp d.T hT.le t)).1))
    (hMargY : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun w => (Y w (scalarTimeClamp d.T hT.le t)).1) = (S.pathLaw : Measure (VectorPath d.T)).map
        (fun w : VectorPath d.T => (w (scalarTimeClamp d.T hT.le t)).1)),
    X =ᵐ[μ] Y

theorem SpecifiedCanonicalFactorFirstWeakLaw.has_pathwise_uniqueness_in_of_density
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le c)
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueIn hT.le c J)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z))
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      (S.pathLaw : Measure (VectorPath d.T)).map
        (fun w : VectorPath d.T => (w (scalarTimeClamp d.T hT.le t)).1) =
          volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact J R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T M q p)
    : S.HasPathwiseUniquenessIn (hT := hT) J := by
  intro Ω _ μ _ ℱ hc X Y hXa hYa B U hB hU hBc hUc hBU hX hY hinit hPos hMargX hMargY
  exact specified_factor_first_pathwise_unique_on_open_factor (hT := hT) (c := c) J hJ huniq
    M hM P hPrice q hq hp hCoef hSob μ ℱ hc X Y hXa hYa B U hB hU hBc hUc hBU hX hY hinit hPos
    ((hMargX.and hMarg).mono (fun _ ht => ht.1.trans ht.2))
    ((hMargY.and hMarg).mono (fun _ ht => ht.1.trans ht.2))

end LSV.OriginalLSVCoefficientValues
