/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! The three-factor Hölder estimate used for the complex Heston moment bound. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- The nonnegative product of three fields is bounded by the product
of their cube-integral norms. -/
theorem lintegral_three_factor_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ ω, f ω*g ω*h ω ∂μ) ≤
      (∫⁻ ω, f ω ^ (3 : ℝ) ∂μ)^(1/3 : ℝ) *
      (∫⁻ ω, g ω ^ (3 : ℝ) ∂μ)^(1/3 : ℝ) *
      (∫⁻ ω, h ω ^ (3 : ℝ) ∂μ)^(1/3 : ℝ) := by
  have hpq : (3 : ℝ).HolderConjugate (3/2) := Real.holderConjugate_iff.mpr (by norm_num)
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  let G (ω : Ω) := g ω^(3/2 : ℝ)
  let H (ω : Ω) := h ω^(3/2 : ℝ)
  have hG : Measurable G := (ENNReal.continuous_rpow_const (y := 3/2)).measurable.comp hg
  have hH : Measurable H := (ENNReal.continuous_rpow_const (y := 3/2)).measurable.comp hh
  have hOuter := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aemeasurable (hg.mul hh).aemeasurable
  have hInner := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2 hG.aemeasurable hH.aemeasurable
  have hs (x : ℝ≥0∞) : (x^(3/2 : ℝ))^(2 : ℝ) = x^(3 : ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  have hInner' : (∫⁻ ω, (g ω*h ω)^(3/2 : ℝ) ∂μ) ≤
      (∫⁻ ω, g ω^(3 : ℝ) ∂μ)^(1/2 : ℝ)*(∫⁻ ω, h ω^(3 : ℝ) ∂μ)^(1/2 : ℝ) := by
    simp only [Pi.mul_apply,G,H,hs] at hInner
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3/2)] using hInner
  have hPower (x : ℝ≥0∞) : (x^(1/2 : ℝ))^(1/(3/2) : ℝ) = x^(1/3 : ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  have hInner'' := ENNReal.rpow_le_rpow hInner' (by norm_num : (0 : ℝ) ≤ 1/(3/2))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/(3/2)),hPower,hPower] at hInner''
  have hOuter' : (∫⁻ ω, f ω*g ω*h ω ∂μ) ≤
      (∫⁻ ω, f ω^(3 : ℝ) ∂μ)^(1/3 : ℝ)*(∫⁻ ω, (g ω*h ω)^(3/2 : ℝ) ∂μ)^(1/(3/2) : ℝ) := by
    simpa only [Pi.mul_apply,mul_assoc] using hOuter
  apply hOuter'.trans
  rw [mul_assoc]
  gcongr

end DufetelleMath.Probability
