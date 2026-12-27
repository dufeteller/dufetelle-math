/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedPositiveRealization
import LSV.StrongExistence.CIRFactorIto

/-! Conditional strong realization of the same selected Heston LSV law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- The factor-first price prefactor for the Heston variance (v(y)=y). -/
noncomputable def hestonPricePrefactor (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  factorFirstPricePrefactor w.2.1 (a (w.1,w.2.1)) (Real.sqrt w.2.2) (ρ w)

private theorem hestonPricePrefactor_measurable (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hρ : Measurable ρ) : Measurable (hestonPricePrefactor a ρ) := by
  let k := fun (w : ℝ × (ℝ × ℝ)) =>
    Real.exp w.2.1 * Real.sqrt (a (w.1,w.2.1)) * Real.sqrt w.2.2
  have hk : Measurable k := (measurable_snd.fst.exp.mul
    (ha.comp (measurable_fst.prodMk measurable_snd.fst)).sqrt).mul measurable_snd.snd.sqrt
  exact (hk.mul hρ).prodMk (hk.mul (measurable_const.sub (hρ.pow_const 2)).sqrt)

/-- The Heston LSV factor-first coefficients for a specified conditional
moment. The square root is only evaluated on positive factor paths in the
realization theorem. -/
noncomputable def hestonFactorFirstCoefficients
    (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ) (M : ℝ × ℝ → ℝ)
    (ha : Measurable a) (hρ : Measurable ρ) (hM : Measurable M) (κ θ σ : ℝ) :
    FactorFirstCoefficients where
  priceB := fun w => (Real.sqrt (M (w.1,w.2.1)))⁻¹ * (hestonPricePrefactor a ρ w).1
  priceU := fun w => (Real.sqrt (M (w.1,w.2.1)))⁻¹ * (hestonPricePrefactor a ρ w).2
  factorDrift := fun w => κ * (θ - w.2)
  factorDiffusion := fun w => σ * Real.sqrt w.2
  priceB_measurable := ((hM.comp (measurable_fst.prodMk measurable_snd.fst)).sqrt.inv).mul
    (hestonPricePrefactor_measurable a ρ ha hρ).fst
  priceU_measurable := ((hM.comp (measurable_fst.prodMk measurable_snd.fst)).sqrt.inv).mul
    (hestonPricePrefactor_measurable a ρ ha hρ).snd
  factorDrift_measurable := measurable_const.mul (measurable_const.sub measurable_snd)
  factorDiffusion_measurable := measurable_const.mul measurable_snd.sqrt

/-- Heston's compact price comparison follows from (H1), the local
correlation condition and the given Sobolev estimate for its moment. -/
theorem heston_positive_price_comparison_ae
    (T : ℝ) (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ) (M : ℝ × ℝ → ℝ) (q : ℝ × ℝ → ℝ≥0∞)
    {p amin amax ρstar : ℝ} (hamin : 0 < amin) (hρ₀ : 0 ≤ ρstar) (hρ₁ : ρstar < 1)
    (haBounds : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax)
    (hρBound : ∀ t ∈ Icc 0 T, ∀ x y, 0 < y → |ρ (t,(x,y))| ≤ ρstar)
    (hLip : ∀ R : ℝ, 0 < R → ∃ La Lr : ℝ, 0 ≤ La ∧ 0 ≤ Lr ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc R⁻¹ R,
        |a (t,x) - a (t,y)| ≤ La * |x-y| ∧ |ρ (t,(x,z)) - ρ (t,(y,z))| ≤ Lr * |x-y|)
    (hSob : PriceInverseRootLocalSobolev T (fun w => (Real.sqrt (M w))⁻¹) q p) :
    PositivePriceComparison T (fun w => (Real.sqrt (M w))⁻¹) q (hestonPricePrefactor a ρ) p := by
  refine ⟨?_,hSob⟩
  intro R hR
  obtain ⟨La,Lr,hLa,hLr,hlip⟩ := hLip R hR
  obtain ⟨C,L,hC,hL,hCompare⟩ := factorFirstPricePrefactor_bounds (R := R) (M := amax)
    hamin (Real.sqrt_nonneg R) hLa (le_refl (0 : ℝ)) hLr hρ₀ hρ₁
  refine ⟨C,L,hC,hL, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hlip] with t ht htLip
  intro x hx y hy z hz
  have hZ : 0 < z := (inv_pos.mpr hR).trans_le hz.1
  have hS : |Real.sqrt z| ≤ Real.sqrt R := by
    rw [abs_of_nonneg (Real.sqrt_nonneg z)]
    exact Real.sqrt_le_sqrt hz.2
  obtain ⟨ha,hρ⟩ := htLip x hx y hy z hz
  exact hCompare hx hy (haBounds t ht x) (haBounds t ht y) hS hS
    (hρBound t ht x z hZ) (hρBound t ht y z hZ) ha (by simp) hρ

/-- Heston's compact price comparison follows from (H1), the local
correlation condition and the given Sobolev estimate for its moment. -/
theorem heston_positive_price_comparison
    (T : ℝ) (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ) (M : ℝ × ℝ → ℝ) (q : ℝ × ℝ → ℝ≥0∞)
    {p amin amax ρstar : ℝ} (hamin : 0 < amin) (hρ₀ : 0 ≤ ρstar) (hρ₁ : ρstar < 1)
    (haBounds : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax)
    (hρBound : ∀ t ∈ Icc 0 T, ∀ x y, 0 < y → |ρ (t,(x,y))| ≤ ρstar)
    (hLip : ∀ R : ℝ, 0 < R → ∃ La Lr : ℝ, 0 ≤ La ∧ 0 ≤ Lr ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc R⁻¹ R,
        |a (t,x) - a (t,y)| ≤ La * |x-y| ∧ |ρ (t,(x,z)) - ρ (t,(y,z))| ≤ Lr * |x-y|)
    (hSob : PriceInverseRootLocalSobolev T (fun w => (Real.sqrt (M w))⁻¹) q p) :
    PositivePriceComparison T (fun w => (Real.sqrt (M w))⁻¹) q (hestonPricePrefactor a ρ) p := by
  apply heston_positive_price_comparison_ae T a ρ M q hamin hρ₀ hρ₁ haBounds hρBound _ hSob
  intro R hR
  obtain ⟨La,Lr,hLa,hLr,hlip⟩ := hLip R hR
  exact ⟨La,Lr,hLa,hLr,(ae_restrict_mem measurableSet_Icc).mono hlip⟩

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Positive scalar uniqueness required by the realization theorem is
proved for CIR from the two actual local Itô equations. -/
theorem heston_positive_factor_unique
    (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ) (M : ℝ × ℝ → ℝ)
    (ha : Measurable a) (hρ : Measurable ρ) (hM : Measurable M) (κ θ σ : ℝ) :
    d.PositiveScalarFactorPathwiseUnique hT.le (hestonFactorFirstCoefficients a ρ M ha hρ hM κ θ σ) := by
  intro Ω _ μ _ ℱ hc B hB hBc X Y J K hXa hYa hJ hK hX hY hinit hpos
  exact d.cir_positive_pathwise_unique hT μ ℱ hc B hB hBc X Y J K hXa hYa κ θ σ
    hJ hK hX hY hinit hpos

/-- Strong Heston LSV realization from the selected positive canonical
weak law and the local Sobolev estimates for its prescribed marginal and
conditional moment. The future weak theorem can supply the source law
without changing the realization or its conclusion. -/
theorem heston_factor_first_realization
    (a : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ) (M : ℝ × ℝ → ℝ)
    (ha : Measurable a) (hρ : Measurable ρ) (hM : Measurable M) (κ θ σ : ℝ)
    (S : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (hestonFactorFirstCoefficients a ρ M ha hρ hM κ θ σ))
    (hPos : ∀ᵐ w ∂(S.pathLaw : Measure (VectorPath d.T)), ∀ t, 0 < (w t).2)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      (S.pathLaw : Measure (VectorPath d.T)).map (fun (w : VectorPath d.T) => (w (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)))
    {p amin amax ρstar : ℝ} (hp : 1 < p) (hamin : 0 < amin) (hρ₀ : 0 ≤ ρstar) (hρ₁ : ρstar < 1)
    (haBounds : ∀ t ∈ Icc 0 d.T, ∀ x, a (t,x) ∈ Icc amin amax)
    (hρBound : ∀ t ∈ Icc 0 d.T, ∀ x y, 0 < y → |ρ (t,(x,y))| ≤ ρstar)
    (hLip : ∀ R : ℝ, 0 < R → ∃ La Lr : ℝ, 0 ≤ La ∧ 0 ≤ Lr ∧
      ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc R⁻¹ R,
        |a (t,x) - a (t,y)| ≤ La * |x-y| ∧ |ρ (t,(x,z)) - ρ (t,(y,z))| ≤ Lr * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T (fun w => (Real.sqrt (M w))⁻¹) q p)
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
    let I := fun (u : VectorPath d.T) => (u ⟨0,le_rfl,hT.le⟩, S.noise u)
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π S.pathLaw ν ∧ (I ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t, relativeCompletedFiltration S.pathLaw (planarNaturalPathFiltration d.T) t] π) ∧
      d.HasSpecifiedFactorFirstEquations hT.le (hestonFactorFirstCoefficients a ρ M ha hρ hM κ θ σ)
        ν 𝒢c π (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  have hCmp := heston_positive_price_comparison d.T a ρ M q hamin hρ₀ hρ₁ haBounds hρBound hLip hSob
  exact S.positive_realization (hT := hT)
    (heston_positive_factor_unique (hT := hT) a ρ M ha hρ hM κ θ σ) hPos
    (fun w => (Real.sqrt (M w))⁻¹) hM.sqrt.inv (hestonPricePrefactor a ρ)
    (fun _ _ => rfl) q hq hMarg hp hCmp ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU

end OriginalLSVCoefficientValues
end LSV
