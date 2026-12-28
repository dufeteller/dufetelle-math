/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightPriceCoefficientLift

/-! Scalar ellipticity and lower-order budgets of continuous calibrated price paths. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {j T : ℝ}

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "Θ" => Icc (0 : ℝ) T

/-- The four collected scalar coefficients have budgets controlled by the
five physical price fields, with the factor one half on the principal term. -/
theorem cirCollectedScalarPricePath_budgets (a b L q : C(Θ,B))
    {aMin aMax bMax LMax qMax : ℝ} (haMin : 0 < aMin) (haMax : 0 ≤ aMax) (hbMax : 0 ≤ bMax)
    (hLMax : 0 ≤ LMax) (hqMax : 0 ≤ qMax)
    (ha : ∀ t, ∀ᵐ x ∂w, aMin ≤ a t x) (hA : ∀ t, ‖a t‖ ≤ aMax)
    (hB : ∀ t, ‖b t‖ ≤ bMax) (hL : ∀ t, ‖L t‖ ≤ LMax) (hQ : ∀ t, ‖q t‖ ≤ qMax) :
    let C := cirCollectedScalarPricePath j a b L q
    let m := aMin/2
    let B₀ := bMax+LMax*(aMax/2)
    let Q₀ := qMax+LMax*bMax
    0 < m ∧ 0 ≤ B₀ ∧ 0 ≤ Q₀ ∧
      (∀ t, ∀ᵐ x ∂w, m ≤ (C t).1 x) ∧
      (∀ t, ‖(C t).2.1‖+‖(C t).2.2.1‖ ≤ B₀) ∧
      ∀ t, ‖(C t).2.2.2‖ ≤ Q₀ := by
  intro C m B₀ Q₀
  refine ⟨by dsimp only [m]; positivity,by dsimp only [B₀]; positivity,by dsimp only [Q₀]; positivity,?_,?_,?_⟩
  · intro t
    filter_upwards [ha t,Lp.coeFn_smul (1/2 : ℝ) (a t)] with x hx he
    change aMin/2 ≤ ((1/2 : ℝ) • a t : B) x
    rw [he,Pi.smul_apply,smul_eq_mul]
    linarith
  · intro t
    have h₁ : ‖(1/2 : ℝ) • a t‖ ≤ aMax/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      linarith only [hA t]
    change ‖b t‖+‖bochnerScalarMul (L t) ((1/2 : ℝ) • a t)‖ ≤ bMax+LMax*(aMax/2)
    exact add_le_add (hB t) ((norm_bochnerScalarMul_le _ _).trans
      (mul_le_mul (hL t) h₁ (norm_nonneg _) hLMax))
  · intro t
    change ‖bochnerScalarMul (L t) (b t)+q t‖ ≤ qMax+LMax*bMax
    calc
      _ ≤ ‖bochnerScalarMul (L t) (b t)‖+‖q t‖ := norm_add_le _ _
      _ ≤ LMax*bMax+qMax := add_le_add
        ((norm_bochnerScalarMul_le _ _).trans (mul_le_mul (hL t) (hB t) (norm_nonneg _) hLMax)) (hQ t)
      _ = _ := add_comm _ _

end DufetelleMath.MathematicalFinance
