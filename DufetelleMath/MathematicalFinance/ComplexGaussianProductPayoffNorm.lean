/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ComplexGaussianProductPayoff

/-! Exact integrated Gaussian norm budgets for the two-increment conditional payoff. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The conditional payoff costs the product of the integrated density norms. -/
theorem norm_complexGaussianProductPayoff_le
    {R q₁ q₂ B : ℝ} (hR : R < 1/2) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    {a₁ a₂ z₁ z₂ : ℂ} (ha₁ : ‖a₁-1‖ ≤ R) (ha₂ : ‖a₂-1‖ ≤ R)
    (φ : ℝ × ℝ → ℂ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ‖complexGaussianProductPayoff φ a₁ a₂ z₁ z₂ q₁ q₂‖ ≤
      B*((∫ x, ‖complexVolatilityGaussianKernel a₁ z₁ q₁ x‖)*
        (∫ x, ‖complexVolatilityGaussianKernel a₂ z₂ q₂ x‖)) := by
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans ha₁
  let G (a z : ℂ) (q x : ℝ) := ‖complexVolatilityGaussianKernel a z q x‖
  have hI {a z : ℂ} {q : ℝ} (ha : ‖a-1‖ ≤ R) (hq : 0 < q) :
      Integrable (G a z q) volume := by
    refine (integrable_complexGaussianDiskMajorant (Z := ‖z‖) hR₀ hR hq).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      dsimp only [G,complexVolatilityGaussianKernel]
      fun_prop
    · exact ae_of_all _ fun x => (norm_norm _).le.trans
        (norm_complexVolatilityGaussianKernel_disk_le hR ha hq (le_refl ‖z‖) x)
  have hp := ((hI (z := z₁) ha₁ hq₁).mul_prod (hI (z := z₂) ha₂ hq₂)).const_mul B
  unfold complexGaussianProductPayoff
  refine (norm_integral_le_of_norm_le hp (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [integral_const_mul,integral_prod_mul]

end DufetelleMath.MathematicalFinance
