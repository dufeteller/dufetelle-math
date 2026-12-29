/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketData

/-! Joint continuity and uniform price regularity of moving market products. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open scoped NNReal
variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {a : Θ → ℝ → ℝ}
local notation "Reg" => HasCIRPriceDerivatives (n+1) (fun (_ : ℤ) => a)

/-- A single price Lipschitz constant is sufficient to turn time
continuity at fixed price into joint continuity. -/
theorem cirMovingMarket_regular (h : Reg) :
    Continuous (fun z : Θ × ℝ => a z.1 z.2) ∧ ∃ K : ℝ≥0, ∀ t, LipschitzWith K (a t) := by
  obtain ⟨L,_,hL⟩ := (h.of_le (show 1 ≤ n+1 by omega)).boundFirst
  have hl (t : Θ) : LipschitzWith L.toNNReal (a t) := by
    refine lipschitzWith_of_nnnorm_deriv_le (h.differentiable 0 t) ?_
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (a t) x‖ ≤ _
    rw [Real.norm_eq_abs]
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (hL 0 t x)).trans (Real.le_coe_toNNReal _)
  exact ⟨continuous_prod_of_continuous_lipschitzWith' _ L.toNNReal hl (h.time 0),_,hl⟩

/-- Uniform price regularity of the product with the calibrated increment. -/
theorem cirMovingMarket_product_regular (h : Reg) {M c : ℝ} {w : Θ × ℝ → ℝ}
    (hw : ∀ t, Differentiable ℝ fun x => w (t,x))
    (hval : ∀ t x, |1+w (t,x)| ≤ 9/2)
    (hd : ∀ t x, |deriv (fun u => w (t,u)) x| ≤ M) :
    ∃ K : ℝ≥0, ∀ t, LipschitzWith K (fun x => c * (a t x * (1+w (t,x)))) := by
  obtain ⟨L,h₀,hL⟩ := (h.of_le (show 1 ≤ n+1 by omega)).boundFirst
  refine ⟨(|c| * (L * (9/2) + L * M)).toNNReal,?_⟩
  intro t
  let f (x : ℝ) := c * (a t x * (1+w (t,x)))
  have he (x : ℝ) : HasDerivAt f (c * (deriv (a t) x * (1+w (t,x)) +
      a t x * deriv (fun u => w (t,u)) x)) x :=
    (((h.differentiable 0 t x).hasDerivAt.mul ((hw t x).hasDerivAt.const_add 1))).const_mul c
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (he x).differentiableAt) ?_
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖deriv f x‖ ≤ _
  rw [(he x).deriv,Real.norm_eq_abs,abs_mul]
  have h₁ : |a t x| ≤ L := (le_add_of_nonneg_right (abs_nonneg _)).trans (hL 0 t x)
  have h₂ : |deriv (a t) x| ≤ L := (le_add_of_nonneg_left (abs_nonneg _)).trans (hL 0 t x)
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (abs_nonneg _))
    (Real.le_coe_toNNReal _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h₂ (hval t x) (abs_nonneg _) h₀)
    (mul_le_mul h₁ (hd t x) (abs_nonneg _) h₀)

end DufetelleMath.MathematicalFinance
