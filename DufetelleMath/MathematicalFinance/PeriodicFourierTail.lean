/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHomogeneousSpectral

/-! Quantitative spectral tails for rectangular frequency cutoffs. -/

open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

theorem one_add_frequencyCutoff_sq_le_periodicUnitFourierWeight
    (N : ℕ) (i : Fin 2 → ℤ) (hi : N < (i 0).natAbs ∨ N < (i 1).natAbs) :
    1 + (2 * Real.pi * N) ^ 2 ≤ periodicUnitFourierWeight i := by
  have hmode (n : ℤ) : ‖rectangleDerivativeMultiplier 1 n‖ = (2 * Real.pi) * n.natAbs := by
    simp [rectangleDerivativeMultiplier]
  have hle (n : ℤ) (hn : N < n.natAbs) :
      (2 * Real.pi * N) ^ 2 ≤ ‖rectangleDerivativeMultiplier 1 n‖ ^ 2 := by
    rw [hmode]
    have hN : (N : ℝ) ≤ n.natAbs := by exact_mod_cast hn.le
    have hπ : 0 ≤ 2 * Real.pi := by positivity
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN hπ) _
  unfold periodicUnitFourierWeight
  rcases hi with h | h
  · linarith only [hle (i 0) h, sq_nonneg ‖rectangleDerivativeMultiplier 1 (i 1)‖]
  · linarith only [hle (i 1) h, sq_nonneg ‖rectangleDerivativeMultiplier 1 (i 0)‖]

/-- The squared tail at order k is bounded by the squared high-order
budget times the inverse cutoff weight to the added Sobolev order. -/
theorem periodicUnitFourierTail_sq_le (N k j : ℕ) (a : (Fin 2 → ℤ) → ℝ≥0∞) :
    (∑' i, if N < (i 0).natAbs ∨ N < (i 1).natAbs then
      ENNReal.ofReal (periodicUnitFourierWeight i ^ k) * a i else 0) ≤
        ENNReal.ofReal ((1 + (2 * Real.pi * N) ^ 2) ^ j)⁻¹ *
          ∑' i, ENNReal.ofReal (periodicUnitFourierWeight i ^ (k+j)) * a i := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  split_ifs with hi
  · let A := 1 + (2 * Real.pi * N) ^ 2
    let w := periodicUnitFourierWeight i
    have ha : 0 < A := by dsimp only [A]; positivity
    have hw : 0 ≤ w := by unfold w periodicUnitFourierWeight; positivity
    have hA : A ^ j ≤ w ^ j := pow_le_pow_left₀ ha.le
      (one_add_frequencyCutoff_sq_le_periodicUnitFourierWeight N i hi) j
    have hp : 0 < A ^ j := pow_pos ha _
    have h : (A ^ j) * w ^ k ≤ w ^ (k+j) := by
      rw [pow_add, mul_comm (w ^ k)]
      exact mul_le_mul_of_nonneg_right hA (pow_nonneg hw _)
    have he : w ^ k ≤ (A ^ j)⁻¹ * w ^ (k+j) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
      exact h
    have hE : ENNReal.ofReal (w ^ k) ≤
        ENNReal.ofReal (A ^ j)⁻¹ * ENNReal.ofReal (w ^ (k+j)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
      exact ENNReal.ofReal_le_ofReal he
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hE zero_le
  · exact zero_le

/-- Taking square roots of finite spectral budgets gives the factor
`(1 + 4 π² N²)^(-j/2)` in the norm estimate. -/
theorem periodicUnitFourierTail_sqrt_le (N k j : ℕ) (a : (Fin 2 → ℤ) → ℝ≥0∞)
    (hfin : (∑' i, ENNReal.ofReal (periodicUnitFourierWeight i ^ (k+j)) * a i) ≠ ⊤) :
    let A := 1 + (2 * Real.pi * N) ^ 2
    let lo := ∑' i, if N < (i 0).natAbs ∨ N < (i 1).natAbs then
      ENNReal.ofReal (periodicUnitFourierWeight i ^ k) * a i else 0
    let hi := ∑' i, ENNReal.ofReal (periodicUnitFourierWeight i ^ (k+j)) * a i
    Real.sqrt lo.toReal ≤ A ^ (-(j : ℝ)/2) * Real.sqrt hi.toReal := by
  intro A lo hi
  have hA : 0 < A := by dsimp only [A]; positivity
  have hnonneg : 0 ≤ (A ^ j)⁻¹ := by positivity
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (periodicUnitFourierTail_sq_le N k j a)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg] at h
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  change Real.sqrt ((A ^ j)⁻¹ * hi.toReal) = _
  rw [Real.sqrt_mul hnonneg]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hA.le,
    ← Real.rpow_mul hA.le]
  congr 1
  ring

end DufetelleMath.MathematicalFinance
