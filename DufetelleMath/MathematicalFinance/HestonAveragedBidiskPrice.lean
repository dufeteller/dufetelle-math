/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.HestonConditionalProductEnvelope
import Foundations.Analysis.DominatedHolomorphicBidiskAverage
import DufetelleMath.MathematicalFinance.HestonBidiskMomentEnvelope

/-! Averaging the two-increment conditional price with a common moment envelope. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem norm_complexVolatilityGaussianMean_le {a : ℂ} {R A : ℝ} (hA : 0 ≤ A)
    (ha : ‖a-1‖ ≤ R) (ρ Z : ℝ) :
    ‖complexVolatilityGaussianMean a ρ Z A‖ ≤ (1+R)*|ρ*Z| + (1+R)^2*(A/2) := by
  have haNorm : ‖a‖ ≤ 1+R := by
    calc
      ‖a‖ = ‖a-1+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖a-1‖+‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith only [ha]
  unfold complexVolatilityGaussianMean
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, norm_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ A/2)]
  exact add_le_add (mul_le_mul_of_nonneg_right haNorm (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) haNorm 2) (by positivity))

/-- The factor-conditioned bounded Borel price has analytic slices after
averaging, whenever its common integrated-score envelope is integrable. -/
theorem separatelyAnalytic_hestonAveragedBidiskPrice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ R B : ℝ} (hR₀ : 0 ≤ R) (hR : R < 1/2) (hρ : 0 < 1-ρ^2)
    {A₁ A₂ Z₁ Z₂ : Ω → ℝ} (hA₁ : Measurable A₁) (hA₂ : Measurable A₂)
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ, 0 < A₂ w)
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B)
    (hI : Integrable (fun w => hestonConditionalIncrementProductEnvelope R ρ B
      (A₁ w) (A₂ w) (Z₁ w) (Z₂ w)) μ) :
    let F (a b : ℂ) (w : Ω) :=
      hestonConditionalIncrementProductPayoff φ ρ (A₁ w) (A₂ w) (Z₁ w) (Z₂ w) a b
    (∀ b ∈ ball (1 : ℂ) R, AnalyticOnNhd ℂ (fun a => ∫ w, F a b w ∂μ) (ball 1 R)) ∧
    (∀ a ∈ ball (1 : ℂ) R, AnalyticOnNhd ℂ (fun b => ∫ w, F a b w ∂μ) (ball 1 R)) := by
  intro F
  have hMeas (a b : ℂ) : AEStronglyMeasurable (F a b) μ := by
    let K (p : Ω × (ℝ × ℝ)) :=
      φ p.2*(complexVolatilityGaussianKernel a
        (complexVolatilityGaussianMean a ρ (Z₁ p.1) (A₁ p.1)) ((1-ρ^2)*A₁ p.1) p.2.1*
      complexVolatilityGaussianKernel b
        (complexVolatilityGaussianMean b ρ (Z₂ p.1) (A₂ p.1)) ((1-ρ^2)*A₂ p.1) p.2.2)
    have hK : Measurable K := by
      dsimp only [K,complexVolatilityGaussianKernel,complexVolatilityGaussianMean]
      fun_prop
    exact hK.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hDiff : ∀ᵐ w ∂μ,
      (∀ b ∈ ball (1 : ℂ) R, DifferentiableOn ℂ (fun a => F a b w) (ball 1 R)) ∧
      (∀ a ∈ ball (1 : ℂ) R, DifferentiableOn ℂ (fun b => F a b w) (ball 1 R)) := by
    filter_upwards [hPos₁,hPos₂] with w hw₁ hw₂
    let z₁ (a : ℂ) := complexVolatilityGaussianMean a ρ (Z₁ w) (A₁ w)
    let z₂ (b : ℂ) := complexVolatilityGaussianMean b ρ (Z₂ w) (A₂ w)
    have hz₁ : DifferentiableOn ℂ z₁ (ball 1 R) := by
      apply Differentiable.differentiableOn
      dsimp only [z₁,complexVolatilityGaussianMean]
      fun_prop
    have hz₂ : DifferentiableOn ℂ z₂ (ball 1 R) := by
      apply Differentiable.differentiableOn
      dsimp only [z₂,complexVolatilityGaussianMean]
      fun_prop
    have hZb₁ (a : ℂ) (ha : a ∈ ball (1 : ℂ) R) :
        ‖z₁ a‖ ≤ (1+R)*|ρ*Z₁ w| + (1+R)^2*(A₁ w/2) :=
      norm_complexVolatilityGaussianMean_le hw₁.le
        ((show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le) ρ (Z₁ w)
    have hZb₂ (a : ℂ) (ha : a ∈ ball (1 : ℂ) R) :
        ‖z₂ a‖ ≤ (1+R)*|ρ*Z₂ w| + (1+R)^2*(A₂ w/2) :=
      norm_complexVolatilityGaussianMean_le hw₂.le
        ((show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le) ρ (Z₂ w)
    have hAnalytic := separatelyAnalytic_complexGaussianProductPayoff hR₀ hR
      (mul_pos hρ hw₁) (mul_pos hρ hw₂) z₁ z₂ hz₁ hz₂ hZb₁ hZb₂ φ hφ hB
    exact ⟨fun b hb => (hAnalytic.1 b hb).differentiableOn,fun a ha => (hAnalytic.2 a ha).differentiableOn⟩
  have hBound : ∀ᵐ w ∂μ, ∀ a ∈ ball (1 : ℂ) R, ∀ b ∈ ball (1 : ℂ) R,
      ‖F a b w‖ ≤ hestonConditionalIncrementProductEnvelope R ρ B (A₁ w) (A₂ w) (Z₁ w) (Z₂ w) := by
    filter_upwards [hPos₁,hPos₂] with w hw₁ hw₂ a ha b hb
    exact norm_hestonConditionalIncrementProductPayoff_le hR hρ hw₁ hw₂
      ((show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le)
      ((show ‖b-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using hb).le) φ hB
  exact separatelyAnalyticOnNhd_integral_of_dominated_bidisk hMeas hDiff hI hBound

end DufetelleMath.MathematicalFinance
