/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ComplexVolatilityGaussianDomination
import Foundations.Analysis.DominatedHolomorphicIntegral
import Mathlib.Analysis.Complex.Exponential

/-! Conditional Fourier pricing against a bounded measurable payoff. -/

open Filter MeasureTheory Metric Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The complex conditional kernel is differentiable on the price disk
for any differentiable path of its complex mean. -/
theorem differentiableOn_complexGaussianKernel (R q x : ℝ) (hR : R < 1/2) (hq : 0 < q)
    (z : ℂ → ℂ) (hz : DifferentiableOn ℂ z (ball 1 R)) :
    DifferentiableOn ℂ (fun a => complexVolatilityGaussianKernel a (z a) q x) (ball 1 R) := by
  intro a ha
  have haR : ‖a-1‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using ha
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at haR
    linarith
  have hq₀ : (Real.sqrt (2*Real.pi*q) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hz' : DifferentiableAt ℂ z a := hz.differentiableAt (isOpen_ball.mem_nhds ha)
  have hNum : DifferentiableAt ℂ (fun b => -((x : ℂ)-z b)^2/((2*q : ℝ) : ℂ)/b^2) a :=
    (((differentiableAt_const (x : ℂ)).sub hz').pow 2).neg.div_const _ |>.div
      (differentiableAt_id.pow 2) (pow_ne_zero _ ha₀)
  have hDen : DifferentiableAt ℂ (fun b : ℂ => b*(Real.sqrt (2*Real.pi*q) : ℂ)) a :=
    differentiableAt_id.mul_const _
  exact (hNum.cexp.div hDen (mul_ne_zero ha₀ hq₀)).differentiableWithinAt

/-- On a complex volatility disk the conditional integral is holomorphic
for a bounded measurable payoff, including coupons with jumps. -/
theorem analyticOnNhd_complexGaussianConditionalPayoff {R q Z B : ℝ}
    (hR₀ : 0 ≤ R) (hR : R < 1/2) (hq : 0 < q)
    (z : ℂ → ℂ) (hz : DifferentiableOn ℂ z (ball 1 R))
    (hZ : ∀ a ∈ ball (1 : ℂ) R, ‖z a‖ ≤ Z)
    (φ : ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun a => ∫ x, φ x*complexVolatilityGaussianKernel a (z a) q x) (ball 1 R) := by
  let F (a : ℂ) (x : ℝ) := φ x*complexVolatilityGaussianKernel a (z a) q x
  let C (x : ℝ) := B*(complexGaussianDiskBudget R q Z*Real.exp (-(complexGaussianDiskRate R q/2)*x^2))
  have hB₀ : 0 ≤ B := (norm_nonneg (φ 0)).trans (hB 0)
  have hMeas (a : ℂ) : AEStronglyMeasurable (F a) volume := by
    refine Measurable.aestronglyMeasurable ?_
    dsimp only [F,complexVolatilityGaussianKernel]
    fun_prop
  have hDiff : ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableOn ℂ (F · x) (ball 1 R) := by
    apply ae_of_all
    intro x a ha
    exact ((differentiableOn_complexGaussianKernel R q x hR hq z hz) a ha).const_mul (φ x)
  have hInt : Integrable C volume := (integrable_complexGaussianDiskMajorant (Z := Z) hR₀ hR hq).const_mul B
  have hBound : ∀ᵐ x ∂(volume : Measure ℝ), ∀ a ∈ ball (1 : ℂ) R, ‖F a x‖ ≤ C x := by
    apply ae_of_all
    intro x a ha
    have haR : ‖a-1‖ ≤ R := (show ‖a-1‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le
    rw [show F a x = φ x*complexVolatilityGaussianKernel a (z a) q x from rfl,norm_mul]
    exact mul_le_mul (hB x) (norm_complexVolatilityGaussianKernel_disk_le hR haR hq (hZ a ha) x)
      (norm_nonneg _) hB₀
  exact analyticOnNhd_integral_of_dominated_ball hMeas hDiff hInt hBound

end DufetelleMath.MathematicalFinance
