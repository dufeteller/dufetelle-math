/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.PositiveMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Primitive moments control the extra price source in (15.9). -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV

/-- On each true conditional probability, the square of the price source
is bounded by the product of the two primitive moments in the book. -/
theorem conditional_price_source_squared_le
    {E : Type*} [MeasurableSpace E] (u : Measure E) [IsProbabilityMeasure u]
    (V L : E → ℝ) (hV : ∀ᵐ y ∂u, 0 < V y) (hiV : Integrable V u)
    (hiInv : Integrable (fun y => ((V y)⁻¹)^4) u)
    (hiL : Integrable (fun y => V y * (L y)^2) u)
    (hiL₄ : Integrable (fun y => (V y)^2 * (L y)^4) u) :
    let M := ∫ y, V y ∂u
    ((∫ y, V y * (L y)^2 ∂u) / M^2)^2 ≤
      (∫ y, ((V y)⁻¹)^4 ∂u) * (∫ y, (V y)^2 * (L y)^4 ∂u) := by
  intro M
  have hM : 0 < M := probability_positive_mean V hiV hV
  have hInv := probability_inverse_mean_power_le V 4 (by norm_num) hV hiV
    (by simpa only [Real.rpow_ofNat] using hiInv)
  simp only [Real.rpow_ofNat] at hInv
  have hL₀ : ∀ᵐ y ∂u, 0 ≤ V y * (L y)^2 :=
    hV.mono (fun _ h => mul_nonneg h.le (sq_nonneg _))
  have hs : (fun y => (V y * (L y)^2)^2) = fun y => (V y)^2 * (L y)^4 := by
    funext y
    ring
  have hL₂ := probability_mean_power_le (fun y => V y * (L y)^2) 2 (by norm_num) hL₀ hiL
    (by simpa only [Real.rpow_two, hs] using hiL₄)
  simp only [Real.rpow_two, hs] at hL₂
  rw [div_eq_mul_inv, mul_pow, ← inv_pow, ← pow_mul]
  change ((∫ y, V y * (L y)^2 ∂u)^2) * (M⁻¹)^4 ≤ _
  rw [mul_comm (∫ y, ((V y)⁻¹)^4 ∂u)]
  exact mul_le_mul hL₂ hInv (by positivity)
    (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (by positivity)))

/-- The square-root product bound on the conditional moment is integrable
against its price marginal by the two primitive moment bounds. -/
theorem conditional_price_source_lintegral_le
    {E : Type*} [MeasurableSpace E] (q : Measure E)
    (P A B : E → ℝ≥0∞) (hA : AEMeasurable A q) (hB : AEMeasurable B q)
    (hP : ∀ᵐ x ∂q, (P x)^2 ≤ A x * B x) :
    (∫⁻ x, P x ∂q) ≤ (∫⁻ x, A x ∂q) ^ (1 / 2 : ℝ) * (∫⁻ x, B x ∂q) ^ (1 / 2 : ℝ) := by
  have hroot : ∀ᵐ x ∂q, P x ≤ A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ) := by
    filter_upwards [hP] with x hx
    have hh := ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hh
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq q Real.HolderConjugate.two_two
    (hA.pow_const (1 / 2 : ℝ)) (hB.pow_const (1 / 2 : ℝ))
  have hH' : (∫⁻ x, A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ) ∂q) ≤
      (∫⁻ x, A x ∂q) ^ (1 / 2 : ℝ) * (∫⁻ x, B x ∂q) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one] using hH
  exact (lintegral_mono_ae hroot).trans hH'

end LSV
