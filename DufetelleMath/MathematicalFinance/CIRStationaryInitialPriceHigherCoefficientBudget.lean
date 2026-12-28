/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceCoefficientPaths

/-! Uniform higher price derivative budgets at the stationary reference. -/

open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The drift and logarithmic test correction have uniform finite-order
price derivative bounds independent of the localization center. -/
theorem exists_norm_cirStationaryInitialPriceCoefficientDerivatives {a b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ k ≤ n, ∀ x, ‖iteratedDeriv k (cirStationaryPriceDrift a b) x‖ ≤ B) ∧
      ∀ k ≤ n, ∀ j x, ‖iteratedDeriv k (cirStationaryPriceTestScore b j) x‖ ≤ C := by
  obtain ⟨M,hM,hS⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le n
  let B := |a/2| *(1+b*M)
  let C := (b+1)*M
  refine ⟨B,C,by dsimp only [B]; positivity,by dsimp only [C]; positivity,?_,?_⟩
  · intro k hk x
    have h₀ : ‖cirPriceBandScore 0 x‖ ≤ M := by simpa only [iteratedDeriv_zero] using hS 0 (Nat.zero_le n) 0 x
    by_cases hz : k = 0
    · subst k
      rw [iteratedDeriv_zero,cirStationaryPriceDrift,norm_mul,Real.norm_eq_abs (a/2)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_mul,Real.norm_of_nonneg hb]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ hb)
    · have hpos : 0 < k := Nat.pos_of_ne_zero hz
      change ‖iteratedDeriv k (fun y => (a/2)*(1+b*cirPriceBandScore 0 y)) x‖ ≤ B
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_add hpos,iteratedDeriv_const_mul_field,
        norm_mul,Real.norm_eq_abs (a/2),norm_mul,Real.norm_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hS k hk 0 x) hb).trans
        (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)
  · intro k hk j x
    have hc : ContDiff ℝ k (fun y => b*cirPriceBandScore 0 y) :=
      (contDiff_const.mul (contDiff_cirPriceBandScore 0)).of_le le_top
    have hj : ContDiff ℝ k (cirPriceBandScore j) := (contDiff_cirPriceBandScore j).of_le le_top
    change ‖iteratedDeriv k ((fun y => b*cirPriceBandScore 0 y) - cirPriceBandScore j) x‖ ≤ C
    rw [iteratedDeriv_sub hc.contDiffAt hj.contDiffAt,iteratedDeriv_const_mul_field]
    calc
      _ ≤ ‖b*iteratedDeriv k (cirPriceBandScore 0) x‖+‖iteratedDeriv k (cirPriceBandScore j) x‖ := norm_sub_le _ _
      _ ≤ b*M+M := by
        rw [norm_mul,Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hS k hk 0 x) hb) (hS k hk j x)
      _ = C := by dsimp only [C]; ring

end DufetelleMath.MathematicalFinance
