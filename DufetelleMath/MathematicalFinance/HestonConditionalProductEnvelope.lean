/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ComplexGaussianProductPayoffNorm

/-! The fixed-factor two-increment Heston price and its score envelope. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The conditional Heston price with a separate complex multiplier on each increment. -/
noncomputable def hestonConditionalIncrementProductPayoff (φ : ℝ × ℝ → ℂ)
    (ρ A₁ A₂ Z₁ Z₂ : ℝ) (a₁ a₂ : ℂ) : ℂ :=
  complexGaussianProductPayoff φ a₁ a₂ (complexVolatilityGaussianMean a₁ ρ Z₁ A₁)
    (complexVolatilityGaussianMean a₂ ρ Z₂ A₂) ((1-ρ^2)*A₁) ((1-ρ^2)*A₂)

/-- The path envelope for the interpolating Heston price. -/
noncomputable def hestonConditionalIncrementProductEnvelope (R ρ B A₁ A₂ Z₁ Z₂ : ℝ) : ℝ :=
  let c := 1-2*R
  let ℓ := R^2/((1-ρ^2)*c)
  B*(1+R)^2/c*Real.exp (ℓ*ρ^2*(Z₁^2/A₁+Z₂^2/A₂)+ℓ*(1+R)^2*(A₁+A₂))

/-- The bounded Borel two-increment payoff has the stated uniform
complex modulus bound for each positive pair of integrated variances. -/
theorem norm_hestonConditionalIncrementProductPayoff_le {R ρ B A₁ A₂ Z₁ Z₂ : ℝ}
    (hR : R < 1/2) (hρ : 0 < 1-ρ^2) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {a₁ a₂ : ℂ} (ha₁ : ‖a₁-1‖ ≤ R) (ha₂ : ‖a₂-1‖ ≤ R)
    (φ : ℝ × ℝ → ℂ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ‖hestonConditionalIncrementProductPayoff φ ρ A₁ A₂ Z₁ Z₂ a₁ a₂‖ ≤
      hestonConditionalIncrementProductEnvelope R ρ B A₁ A₂ Z₁ Z₂ := by
  let c := 1-2*R
  let c₀ := 1-ρ^2
  let ℓ := R^2/(c₀*c)
  let P := (1+R)/Real.sqrt c
  let e (A Z : ℝ) := ℓ*(ρ^2*Z^2/A+(1+R)^2*A)
  have hc : 0 < c := by dsimp only [c]; linarith
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans ha₁
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hB₀ : 0 ≤ B := (norm_nonneg (φ (0,0))).trans (hB _)
  let u := ∫ x, ‖complexVolatilityGaussianKernel a₁
    (complexVolatilityGaussianMean a₁ ρ Z₁ A₁) (c₀*A₁) x‖
  let v := ∫ x, ‖complexVolatilityGaussianKernel a₂
    (complexVolatilityGaussianMean a₂ ρ Z₂ A₂) (c₀*A₂) x‖
  have h₁ : u ≤ P*Real.exp (e A₁ Z₁) :=
    integral_norm_complexVolatilityGaussianKernel_le hR ha₁ hρ hA₁ ρ Z₁
  have h₂ : v ≤ P*Real.exp (e A₂ Z₂) :=
    integral_norm_complexVolatilityGaussianKernel_le hR ha₂ hρ hA₂ ρ Z₂
  have hv : 0 ≤ v := integral_nonneg fun _ => norm_nonneg _
  have hUpper : ‖hestonConditionalIncrementProductPayoff φ ρ A₁ A₂ Z₁ Z₂ a₁ a₂‖ ≤ B*(u*v) :=
    norm_complexGaussianProductPayoff_le hR (mul_pos hρ hA₁) (mul_pos hρ hA₂) ha₁ ha₂ φ hB
  have hExp : e A₁ Z₁+e A₂ Z₂ = ℓ*ρ^2*(Z₁^2/A₁+Z₂^2/A₂)+ℓ*(1+R)^2*(A₁+A₂) := by
    dsimp only [e]
    ring
  calc
    _ ≤ B*((P*Real.exp (e A₁ Z₁))*(P*Real.exp (e A₂ Z₂))) :=
      hUpper.trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hv (mul_nonneg hP (Real.exp_nonneg _))) hB₀)
    _ = B*P^2*Real.exp (e A₁ Z₁+e A₂ Z₂) := by rw [Real.exp_add]; ring
    _ = _ := by
      rw [hExp]
      dsimp only [hestonConditionalIncrementProductEnvelope,P]
      rw [div_pow,Real.sq_sqrt hc.le]
      ring

end DufetelleMath.MathematicalFinance
