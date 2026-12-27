/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedContinuousIntegralConstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- A bounded progressive multiplier of a finite-energy conductor
has its own continuous finite-energy Itô integral on the same driver. -/
theorem exists_continuous_finiteEnergyItoIntegral_mul_of_bounded
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (U G : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hU : IsStronglyProgressive ℱ U) (hG : IsStronglyProgressive ℱ G)
    (hE : MemLp (fun w : Ω × ℝ => d.progressiveRealExtension hT.le U w.2 w.1) 2
      (μ.prod (volume.restrict (Ioc 0 d.T))))
    {C : ℝ} (hC : ∀ ω t, |G t ω| ≤ C) :
    ∃ K : Ω → C(Icc (0 : ℝ) d.T, ℝ), Measurable K ∧
      Martingale (fun t ω => K ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (d.progressiveRealExtension hT.le (fun t ω => G t ω*U t ω)) (fun t ω => K ω t) := by
  have hp := hG.mul hU
  refine d.exists_continuous_finiteEnergyItoIntegral_of_progressive hT μ ℱ W hW hWsq hW₂ hWc _ hp ?_
  refine (hE.norm.const_mul C).mono'
    ((d.progressiveRealExtension_measurable hT.le ℱ _ hp).comp measurable_swap).aestronglyMeasurable ?_
  apply ae_of_all _
  intro w
  simp only [progressiveRealExtension,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)

/-- The finite-energy integral starts at zero almost surely, by its
isometry on the empty initial time interval. -/
theorem IsFiniteEnergyItoIntegral.ae_eq_zero_initial
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) :
    ∀ᵐ ω ∂μ, J ⟨0,le_rfl,hT.le⟩ ω = 0 := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hZero : (∫ ω, (J t₀ ω)^2 ∂μ) = 0 := by
    simpa [t₀] using hJ.isometry (hT := hT) hW hQ hW₂ t₀
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hJ.integral_memLp t₀).integrable_sq).mp hZero).mono
    (fun ω h => eq_zero_of_pow_eq_zero h)

end LSV.OriginalLSVCoefficientValues
