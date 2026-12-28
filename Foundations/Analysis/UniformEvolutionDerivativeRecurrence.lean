/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform bounds for successive derivatives of a family of evolutions. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- If the order-zero inverse bound and the differentiated operator bounds
are uniform, then the differentiated state bounds are uniform at every
finite order. The scale of the data may vary with the center. -/
theorem exists_uniform_evolutionDerivative_bound_of_recurrence {ι : Type*}
    (state : ι → ℕ → ℝ) (data : ι → ℝ) (F A : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hF : ∀ k, 0 ≤ F k) (hA : ∀ k, 0 ≤ A k) (hData : ∀ j, 0 ≤ data j)
    (h : ∀ k j, state j k ≤ C*(F k*data j+
      ∑ i ∈ Finset.range k, (k.choose (i+1) : ℝ)*A (i+1)*state j (k-(i+1))))
    (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j, state j k ≤ K*data j := by
  induction n with
  | zero =>
    refine ⟨C*F 0,mul_nonneg hC (hF _),?_⟩
    intro k hk j
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simpa only [Finset.range_zero,Finset.sum_empty,add_zero,← mul_assoc] using h 0 j
  | succ n ih =>
    obtain ⟨K,hK,hLower⟩ := ih
    let L := C*(F (n+1)+∑ i ∈ Finset.range (n+1), ((n+1).choose (i+1) : ℝ)*A (i+1)*K)
    refine ⟨max K L,hK.trans (le_max_left _ _),?_⟩
    intro k hk j
    by_cases hkn : k ≤ n
    · exact (hLower k hkn j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hData j))
    · have he : k = n+1 := by omega
      subst k
      have hSum : (∑ i ∈ Finset.range (n+1), ((n+1).choose (i+1) : ℝ)*A (i+1)*state j ((n+1)-(i+1))) ≤
          (∑ i ∈ Finset.range (n+1), ((n+1).choose (i+1) : ℝ)*A (i+1)*K)*data j := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        calc
          _ ≤ ((n+1).choose (i+1) : ℝ)*A (i+1)*(K*data j) :=
            mul_le_mul_of_nonneg_left (hLower (n+1-(i+1)) (by omega) j)
              (mul_nonneg (by positivity) (hA _))
          _ = _ := by ring
      calc
        _ ≤ C*(F (n+1)*data j+(∑ i ∈ Finset.range (n+1), ((n+1).choose (i+1) : ℝ)*A (i+1)*K)*data j) :=
          (h (n+1) j).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hSum) hC)
        _ = L*data j := by dsimp only [L]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hData j)

end DufetelleMath.Analysis
