/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition154
import LSV.StrongExistence.FactorFirstRotation
import LSV.StrongExistence.FactorFirstPrice

/-! The rotation is compatible with arbitrary weak probability bases. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Rotate the two drivers of a weak solution given by its exponential
price equation. The factor and state paths are unchanged and the two
factor-first integrals are genuine local Itô integrals. -/
theorem arbitrary_exponential_factor_first_rotation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (A B : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hGap : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ r)
    (hAB : Martingale (fun t w => A w t * B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (S L : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hS : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t z => Real.exp (X z t).1 *
        Real.sqrt (a (t.val,(X z t).1)) * Real.sqrt (v (t.val,X z t)) *
        (Real.sqrt (M (t.val,(X z t).1)))⁻¹)) S)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t z => σ (t.val,(X z t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      Real.exp (X w t).1 = Real.exp (X w ⟨0,le_rfl,hT.le⟩).1 + S w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t) :
    let c := FactorFirstCoefficients.ofCalibrated a M b σ v ρ ha hM hb hσ hv hρ
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ W : Ω → VectorPath d.T,
      (∀ w t, (W w t).1 = B w t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱc (fun t w => (W w t).1) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱc (fun t w => (W w t).2) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (ℱc s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
      d.HasSpecifiedFactorFirstEquations hT.le c μ ℱc X (fun t w => (W w t).1) (fun t w => (W w t).2) ∧
      ∀ b' k' : ℝ × (ℝ × ℝ) → ℝ, Measurable k' →
        (∃ J' : Ω → C(Icc (0 : ℝ) d.T, ℝ),
          d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
            (d.progressiveRealExtension hT.le (fun t w => k' (t.val,X w t))) J' ∧
          (∀ᵐ w ∂μ, IntegrableOn
            (fun s => b' (s,X w (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T)) ∧
          ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
            (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 +
              planarPathCoefficientIntegral b' d.T hT.le t.val (X w) + J' w t) →
        d.HasFactorFirstLogPriceEquation hT.le b' (fun z => k' z * ρ z)
          (fun z => k' z * Real.sqrt (1 - (ρ z)^2)) μ ℱc X
          (fun t w => (W w t).1) (fun t w => (W w t).2) := by
  intro c ℱc
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let corr (t : Icc (0 : ℝ) d.T) (w : Ω) := ρ (t.val,X w t)
  let k₀ (z : ℝ × (ℝ × ℝ)) := Real.exp z.2.1 * Real.sqrt (a (z.1,z.2.1)) *
    Real.sqrt (v z) * (Real.sqrt (M (z.1,z.2.1)))⁻¹
  let k (t : Icc (0 : ℝ) d.T) (w : Ω) := k₀ (t.val,X w t)
  have hXc : StronglyAdapted ℱc (fun t w => X w t) :=
    fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t)
  have hc := adapted_path_coefficient_progressive ℱc X hXc ρ hρ
  have hk₀ : Measurable k₀ := by dsimp [k₀]; fun_prop
  have hk := adapted_path_coefficient_progressive ℱ X hXa k₀ hk₀
  have hkc := adapted_path_coefficient_progressive ℱc X hXc k₀ hk₀
  have hWc := fun w => (A w).continuous
  have hBc := fun w => (B w).continuous
  have hS := hS.relativeCompleted (hT := hT) hA hWc hk
  have hL := hL.relativeCompleted (hT := hT) hB hBc
    (adapted_path_coefficient_progressive ℱ X hXa (fun z => σ (z.1,z.2.2))
      (hσ.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hAB := martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hAB
  have hAraw := hA
  have hA := hA.relativeCompleted
  have hB := hB.relativeCompleted
  have hcomplete := relativeCompletedFiltration_idempotent μ ℱ
  obtain ⟨J,K,_,_,_,_,hU,hBU,hAU,hpair⟩ := d.exists_factor_first_rotation hT μ ℱc
    (fun t w => A w t) (fun t w => B w t) corr hA hB
    (fun w => (A w).continuous) (fun w => (B w).continuous) hc r hr hr₁
    (fun t w => hGap t.val t.2 (X w t)) hAB hcomplete
  let U (t : Icc (0 : ℝ) d.T) (w : Ω) := J w t + K w t
  have hUc (w : Ω) : Continuous (U · w) := (J w).continuous.add (K w).continuous
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := d.exists_factor_first_price_integrals hT μ ℱc hcomplete
    (fun t w => A w t) (fun t w => B w t) U k corr hA hB hU
    (fun w => (A w).continuous) (fun w => (B w).continuous) hUc hkc hc
    (fun t w => (hGap t.val t.2 (X w t)).trans hr₁.le) hAB hAU hBU S hS
  let W : Ω → VectorPath d.T := fun w => (B w).prodMk (J w + K w)
  have hp (t w) : c.priceB (t.val,X w t) = k t w * corr t w := by
    change ((Real.sqrt (M (t.val,(X w t).1)))⁻¹ •
      factorFirstPricePrefactor (X w t).1 (a (t.val,(X w t).1))
        (Real.sqrt (v (t.val,X w t))) (corr t w)).1 = _
    simp only [factorFirstPricePrefactor,factorFirstCorrelation,Prod.smul_fst,smul_eq_mul,k,k₀]
    ring
  have hq (t w) : c.priceU (t.val,X w t) = k t w * Real.sqrt (1 - (corr t w)^2) := by
    change ((Real.sqrt (M (t.val,(X w t).1)))⁻¹ •
      factorFirstPricePrefactor (X w t).1 (a (t.val,(X w t).1))
        (Real.sqrt (v (t.val,X w t))) (corr t w)).2 = _
    simp only [factorFirstPricePrefactor,factorFirstCorrelation,Prod.smul_snd,smul_eq_mul,k,k₀]
    ring
  refine ⟨W,(fun _ _ => rfl),hB,hU,hpair,?_,?_⟩
  · refine ⟨P,Q,L,?_,?_,hL,?_⟩
    · change d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc (fun t w => B w t) _ P
      simpa only [hp] using hP
    · change d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc U _ Q
      simpa only [hq] using hQ
    · filter_upwards [hEq,hPQ] with w hw hw' t
      refine ⟨?_,(hw t).2⟩
      rw [(hw t).1,hw' t]
      ring
  · intro b' k' hk' hLog
    obtain ⟨J',hJ',hd,hE⟩ := hLog
    let g (t : Icc (0 : ℝ) d.T) (w : Ω) := k' (t.val,X w t)
    have hg := adapted_path_coefficient_progressive ℱ X hXa k' hk'
    have hgc := adapted_path_coefficient_progressive ℱc X hXc k' hk'
    obtain ⟨P',Q',hP',hQ',hPQ'⟩ := d.exists_factor_first_price_integrals
      hT μ ℱc hcomplete (fun t w => A w t) (fun t w => B w t) U g corr hA hB hU hWc hBc hUc
      hgc hc (fun t w => (hGap t.val t.2 (X w t)).trans hr₁.le) hAB hAU hBU J'
      (hJ'.relativeCompleted (hT := hT) hAraw hWc hg)
    refine ⟨P',Q',hP',hQ',hd,?_⟩
    filter_upwards [hE,hPQ'] with w hw he t
    rw [hw t,he t]
    ring

end LSV.OriginalLSVCoefficientValues
