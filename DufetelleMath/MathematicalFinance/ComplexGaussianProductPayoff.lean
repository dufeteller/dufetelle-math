/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ComplexGaussianConditionalPayoff
import Mathlib.MeasureTheory.Integral.Prod

/-! Separate holomorphy of bounded two-increment conditional payoffs. -/

open Filter MeasureTheory Metric Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The conditional payoff on two independent Gaussian increments may
couple both prices and may be any bounded Borel function. -/
noncomputable def complexGaussianProductPayoff (φ : ℝ × ℝ → ℂ)
    (a₁ a₂ z₁ z₂ : ℂ) (q₁ q₂ : ℝ) : ℂ :=
  ∫ x : ℝ × ℝ, φ x*(complexVolatilityGaussianKernel a₁ z₁ q₁ x.1*
    complexVolatilityGaussianKernel a₂ z₂ q₂ x.2) ∂(volume.prod volume)

private theorem analyticOnNhd_complexGaussianProductPayoff_left {R q₁ q₂ Z₁ Z₂ B : ℝ}
    (hR₀ : 0 ≤ R) (hR : R < 1/2) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (z₁ : ℂ → ℂ) (hz₁ : DifferentiableOn ℂ z₁ (ball 1 R))
    (hZ₁ : ∀ a ∈ ball (1 : ℂ) R, ‖z₁ a‖ ≤ Z₁)
    {a₂ z₂ : ℂ} (ha₂ : ‖a₂-1‖ ≤ R) (hZ₂ : ‖z₂‖ ≤ Z₂)
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun a => complexGaussianProductPayoff φ a a₂ (z₁ a) z₂ q₁ q₂) (ball 1 R) := by
  let G₁ (x : ℝ) := complexGaussianDiskBudget R q₁ Z₁*Real.exp (-(complexGaussianDiskRate R q₁/2)*x^2)
  let G₂ (x : ℝ) := complexGaussianDiskBudget R q₂ Z₂*Real.exp (-(complexGaussianDiskRate R q₂/2)*x^2)
  let F (a : ℂ) (x : ℝ × ℝ) := φ x*(complexVolatilityGaussianKernel a (z₁ a) q₁ x.1*
    complexVolatilityGaussianKernel a₂ z₂ q₂ x.2)
  have hB₀ : 0 ≤ B := (norm_nonneg (φ (0,0))).trans (hB _)
  have hMeas (a : ℂ) : AEStronglyMeasurable (F a) (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    dsimp only [F,complexVolatilityGaussianKernel]
    fun_prop
  have hDiff : ∀ᵐ x ∂((volume : Measure ℝ).prod volume), DifferentiableOn ℂ (F · x) (ball 1 R) := by
    apply ae_of_all
    intro x a ha
    exact (((differentiableOn_complexGaussianKernel R q₁ x.1 hR hq₁ z₁ hz₁) a ha).mul_const _).const_mul (φ x)
  have hG₁ : Integrable G₁ volume := integrable_complexGaussianDiskMajorant hR₀ hR hq₁
  have hG₂ : Integrable G₂ volume := integrable_complexGaussianDiskMajorant hR₀ hR hq₂
  have hI : Integrable (fun x : ℝ × ℝ => B*(G₁ x.1*G₂ x.2)) (volume.prod volume) :=
    (hG₁.mul_prod hG₂).const_mul B
  have hBound : ∀ᵐ x ∂((volume : Measure ℝ).prod volume), ∀ a ∈ ball (1 : ℂ) R, ‖F a x‖ ≤ B*(G₁ x.1*G₂ x.2) := by
    apply ae_of_all
    intro x a ha
    have haR : ‖a-1‖ ≤ R := (show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le
    have h₁ : ‖complexVolatilityGaussianKernel a (z₁ a) q₁ x.1‖ ≤ G₁ x.1 :=
      norm_complexVolatilityGaussianKernel_disk_le hR haR hq₁ (hZ₁ a ha) x.1
    have h₂ : ‖complexVolatilityGaussianKernel a₂ z₂ q₂ x.2‖ ≤ G₂ x.2 :=
      norm_complexVolatilityGaussianKernel_disk_le hR ha₂ hq₂ hZ₂ x.2
    have hProd := mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
    dsimp only [F]
    rw [norm_mul,norm_mul]
    exact mul_le_mul (hB x) hProd (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB₀
  exact analyticOnNhd_integral_of_dominated_ball hMeas hDiff hI hBound

/-- On the open bidisk each volatility parameter has an analytic
conditional price slice, without requiring continuity of the payoff. -/
theorem separatelyAnalytic_complexGaussianProductPayoff {R q₁ q₂ Z₁ Z₂ B : ℝ}
    (hR₀ : 0 ≤ R) (hR : R < 1/2) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (z₁ z₂ : ℂ → ℂ) (hz₁ : DifferentiableOn ℂ z₁ (ball 1 R)) (hz₂ : DifferentiableOn ℂ z₂ (ball 1 R))
    (hZ₁ : ∀ a ∈ ball (1 : ℂ) R, ‖z₁ a‖ ≤ Z₁) (hZ₂ : ∀ a ∈ ball (1 : ℂ) R, ‖z₂ a‖ ≤ Z₂)
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    (∀ a₂ ∈ ball (1 : ℂ) R, AnalyticOnNhd ℂ
      (fun a => complexGaussianProductPayoff φ a a₂ (z₁ a) (z₂ a₂) q₁ q₂) (ball 1 R)) ∧
    (∀ a₁ ∈ ball (1 : ℂ) R, AnalyticOnNhd ℂ
      (fun a => complexGaussianProductPayoff φ a₁ a (z₁ a₁) (z₂ a) q₁ q₂) (ball 1 R)) := by
  refine ⟨?_,?_⟩
  · intro a ha
    exact analyticOnNhd_complexGaussianProductPayoff_left hR₀ hR hq₁ hq₂ z₁ hz₁ hZ₁
      ((show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le) (hZ₂ a ha) φ hφ hB
  · intro a ha
    have h := analyticOnNhd_complexGaussianProductPayoff_left hR₀ hR hq₂ hq₁ z₂ hz₂ hZ₂
      ((show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le) (hZ₁ a ha)
      (φ ∘ Prod.swap) (hφ.comp measurable_swap) (fun x => hB x.swap)
    have hSwap (b : ℂ) :
        complexGaussianProductPayoff (φ ∘ Prod.swap) b a (z₂ b) (z₁ a) q₂ q₁ =
        complexGaussianProductPayoff φ a b (z₁ a) (z₂ b) q₁ q₂ := by
      unfold complexGaussianProductPayoff
      rw [← integral_prod_swap]
      apply integral_congr_ae
      exact ae_of_all _ fun x => congrArg (φ x * ·) (mul_comm _ _)
    rw [← funext hSwap]
    exact h

end DufetelleMath.MathematicalFinance
