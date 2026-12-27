/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ContinuousDensityProbability
import LSV.WeightedHolderBudgets
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
open scoped ENNReal

namespace LSV.FluxEstimates

noncomputable section

def kernelLaw (K : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (K z))

def dilatedKernel (K : ℝ → ℝ) (h : ℝ) (z : ℝ) : ℝ := K (z / h) / h

/-- The probability-law pushforward is precisely the usual scaled kernel. -/
theorem dilatedKernel_law (K : ℝ → ℝ) (h : ℝ) (hh : 0 < h) (hK : Measurable K) :
    (kernelLaw K).map (fun z => h * z) = kernelLaw (dilatedKernel K h) := by
  let scale : ℝ → ℝ := fun z => h * z
  have hm : Measurable scale := measurable_const.mul measurable_id
  have hw : Measure.map scale (volume : Measure ℝ) = ENNReal.ofReal h⁻¹ • volume := by
    simpa [scale, smul_eq_mul, Module.finrank_self, abs_of_nonneg (inv_nonneg.mpr hh.le)]
      using Measure.map_addHaar_smul (volume : Measure ℝ) hh.ne'
  ext S hS
  rw [Measure.map_apply hm hS, kernelLaw, kernelLaw, withDensity_apply _ (hm hS),
    withDensity_apply _ hS]
  let g : ℝ → ℝ≥0∞ := S.indicator (fun z => ENNReal.ofReal (K (z/h)))
  have hg : Measurable g := ((hK.comp (measurable_id.div_const h)).ennreal_ofReal).indicator hS
  calc
    (∫⁻ z in scale ⁻¹' S, ENNReal.ofReal (K z)) = ∫⁻ z, g (scale z) := by
      rw [← lintegral_indicator (hm hS)]
      apply lintegral_congr
      intro z
      have hz : scale z / h = z := by dsimp [scale]; field_simp [hh.ne']
      by_cases hzS : scale z ∈ S <;> simp [g, hzS, hz]
    _ = ∫⁻ z, g z ∂Measure.map scale volume := (lintegral_map hg hm).symm
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ z, g z := by rw [hw, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ z in S, ENNReal.ofReal (dilatedKernel K h z) := by
      rw [← lintegral_const_mul _ hg, ← lintegral_indicator hS]
      apply lintegral_congr
      intro z
      by_cases hzS : z ∈ S
      · simp only [g, indicator_of_mem hzS, dilatedKernel]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
        congr 1
        exact (div_eq_inv_mul _ _).symm
      · simp [g, hzS]

/-- Probability and finite first moment transport under the same kernel map. -/
theorem dilatedKernel_first_moment (K : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hK : Measurable K) (hK0 : ∀ z, 0 ≤ K z)
    (hi : Integrable K volume) (hunit : (∫ z, K z) = 1)
    (hfirst : Integrable (fun z => K z * |z|) volume) :
    IsProbabilityMeasure (kernelLaw (dilatedKernel K h)) ∧
      Integrable (fun z : ℝ => |z|) (kernelLaw (dilatedKernel K h)) ∧
      (∫ z, |z| ∂kernelLaw (dilatedKernel K h)) = h * ∫ z, K z * |z| := by
  let scale : ℝ → ℝ := fun z => h * z
  have hm : Measurable scale := measurable_const.mul measurable_id
  have he : (kernelLaw K).map scale = kernelLaw (dilatedKernel K h) :=
    dilatedKernel_law K h hh hK
  haveI : IsProbabilityMeasure (kernelLaw K) := LSV.withDensity_probability volume K
    hi (ae_of_all _ hK0) hunit
  have habs : Integrable (fun z : ℝ => |z|) (kernelLaw K) :=
    (LSV.weightedDensity_integrable_iff K _ hK.aemeasurable (ae_of_all _ hK0)).2 hfirst
  rw [← he]
  have hprob : IsProbabilityMeasure ((kernelLaw K).map scale) := by
    apply isProbabilityMeasure_iff.mpr
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  refine ⟨hprob, ?_, ?_⟩
  · apply (integrable_map_measure continuous_abs.stronglyMeasurable.aestronglyMeasurable
      hm.aemeasurable).2
    simpa [Function.comp_def, scale, abs_mul, abs_of_pos hh] using habs.const_mul h
  · rw [integral_map_of_stronglyMeasurable hm continuous_abs.stronglyMeasurable]
    simp only [scale, Function.comp_def, abs_mul, abs_of_pos hh, integral_const_mul]
    rw [kernelLaw, LSV.integral_withDensity_ofReal volume K hK.aemeasurable (ae_of_all _ hK0)]

end

end LSV.FluxEstimates
