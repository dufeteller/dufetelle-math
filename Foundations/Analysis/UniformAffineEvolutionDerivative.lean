/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothLinearEvolutionDerivativeBound
import Foundations.Analysis.UniformEvolutionDerivativeRecurrence

/-! Simultaneous finite-order bounds for smooth families of linear evolutions. -/

open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

private theorem exists_uniform_evolutionDerivative_bound_of_finite_recurrence {ι : Type*}
    (state : ι → ℕ → ℝ) (data : ι → ℝ) (F A : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hF : ∀ k, 0 ≤ F k) (hA : ∀ k, 0 ≤ A k) (hData : ∀ j, 0 ≤ data j)
    (hState : ∀ j k, 0 ≤ state j k) (n : ℕ)
    (h : ∀ k ≤ n, ∀ j, state j k ≤ C*(F k*data j+
      ∑ i ∈ Finset.range k, (k.choose (i+1) : ℝ)*A (i+1)*state j (k-(i+1)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j, state j k ≤ K*data j := by
  let s (j : ι) (k : ℕ) := if k ≤ n then state j k else 0
  have hs₀ (j : ι) (k : ℕ) : 0 ≤ s j k := by unfold s; split <;> first | exact hState j k | exact le_rfl
  have hs (k : ℕ) (j : ι) : s j k ≤ C*(F k*data j+
      ∑ i ∈ Finset.range k, (k.choose (i+1) : ℝ)*A (i+1)*s j (k-(i+1))) := by
    by_cases hk : k ≤ n
    · have hSum : (∑ i ∈ Finset.range k, (k.choose (i+1) : ℝ)*A (i+1)*s j (k-(i+1))) =
          ∑ i ∈ Finset.range k, (k.choose (i+1) : ℝ)*A (i+1)*state j (k-(i+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [s,ite_eq_left ((Nat.sub_le k (i+1)).trans hk)]
      rw [hSum]
      simpa only [s,ite_eq_left hk] using h k hk j
    · rw [show s j k = 0 by simp [s,hk]]
      exact mul_nonneg hC (add_nonneg (mul_nonneg (hF _) (hData _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA _)) (hs₀ _ _)))
  obtain ⟨K,hK,hb⟩ := exists_uniform_evolutionDerivative_bound_of_recurrence s data F A C hC hF hA hData hs n
  exact ⟨K,hK,fun k hk j => by simpa only [s,ite_eq_left hk] using hb k hk j⟩

private theorem iteratedDeriv_affine_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (D : F) (a : ℝ → E) {n : ℕ} (hn : 0 < n) {d : ℝ}
    (ha : ContDiffAt ℝ n a d) :
    iteratedDeriv n (fun t => D+L (a t)) d = L (iteratedDeriv n a d) := by
  rw [iteratedDeriv_const_add (f := fun t => L (a t)) (x := d) hn D]
  change iteratedDeriv n (L ∘ a) d = _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [L.iteratedFDeriv_comp_left ha (show (n : ℕ∞ω) ≤ n from le_rfl)]
  rfl

private theorem norm_iteratedDeriv_affine_linear_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (D : F) (a : ℝ → E) {n : ℕ} (hn : 0 < n) {d : ℝ}
    (ha : ContDiffAt ℝ n a d) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    ‖iteratedDeriv n (fun t => D+L (a t)) d‖ ≤ ‖iteratedDeriv n a d‖ := by
  rw [iteratedDeriv_affine_linear L D a hn ha]
  exact hL _

section

variable {ι : Type*} {X Y : ι → Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

/-- The order-zero inverse budget and finite operator and forcing jets give
simultaneous state derivative bounds in a family of graph spaces. -/
theorem exists_uniform_smoothLinearEvolution_derivative_bounds
    (A : ∀ j, ℝ → X j →L[ℝ] Y j) (F : ∀ j, ℝ → Y j) (u : ∀ j, ℝ → X j)
    (n : ℕ) (data : ι → ℝ) (Aa Fa : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hAa : ∀ i, 0 ≤ Aa i) (hFa : ∀ i, 0 ≤ Fa i) (hData : ∀ j, 0 ≤ data j)
    (hA : ∀ j, ContDiff ℝ n (A j)) (hF : ∀ j, ContDiff ℝ n (F j)) (hu : ∀ j, ContDiff ℝ n (u j))
    (he : ∀ j t, A j t (u j t) = F j t) (hInv : ∀ j x, ‖x‖ ≤ C*‖A j 0 x‖)
    (hAb : ∀ j k, 0 < k → k ≤ n → ‖iteratedDeriv k (A j) 0‖ ≤ Aa k)
    (hFb : ∀ j k, k ≤ n → ‖iteratedDeriv k (F j) 0‖ ≤ Fa k*data j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j, ‖iteratedDeriv k (u j) 0‖ ≤ K*data j := by
  let s (j : ι) (k : ℕ) := ‖iteratedDeriv k (u j) 0‖
  refine exists_uniform_evolutionDerivative_bound_of_finite_recurrence s data Fa Aa C hC hFa hAa hData
    (fun j k => norm_nonneg (iteratedDeriv k (u j) 0)) n ?_
  intro k hk j
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  refine (norm_iteratedDeriv_solution_of_linear_eq (A j) (F j) (u j) k 0
    ((hA j).of_le hk') ((hF j).of_le hk') ((hu j).of_le hk') (he j) hC (hInv j)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add (hFb j k hk)
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i+1 ≤ n := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAb j (i+1) (Nat.zero_lt_succ i) hi') (by positivity)) (norm_nonneg _)

end

section

variable {ι : Type*} {X Y S : ι → Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, NormedAddCommGroup (S j)] [∀ j, NormedSpace ℝ (S j)]

/-- For an affine evolution operator the derivatives of its coefficient class
alone supply the uniform operator budget at positive order. -/
theorem exists_uniform_smoothAffineEvolution_derivative_bounds
    (D : ∀ j, X j →L[ℝ] Y j) (R : ∀ j, S j →L[ℝ] (X j →L[ℝ] Y j)) (a : ∀ j, ℝ → S j)
    (F : ∀ j, ℝ → Y j) (u : ∀ j, ℝ → X j)
    (n : ℕ) (data : ι → ℝ) (Aa Fa : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hAa : ∀ i, 0 ≤ Aa i) (hFa : ∀ i, 0 ≤ Fa i) (hData : ∀ j, 0 ≤ data j)
    (ha : ∀ j, ContDiff ℝ n (a j)) (hF : ∀ j, ContDiff ℝ n (F j)) (hu : ∀ j, ContDiff ℝ n (u j))
    (hR : ∀ j x, ‖R j x‖ ≤ ‖x‖)
    (he : ∀ j t, (D j+R j (a j t)) (u j t) = F j t)
    (hInv : ∀ j x, ‖x‖ ≤ C*‖(D j+R j (a j 0)) x‖)
    (hab : ∀ j k, 0 < k → k ≤ n → ‖iteratedDeriv k (a j) 0‖ ≤ Aa k)
    (hFb : ∀ j k, k ≤ n → ‖iteratedDeriv k (F j) 0‖ ≤ Fa k*data j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j, ‖iteratedDeriv k (u j) 0‖ ≤ K*data j := by
  let A (j : ι) (t : ℝ) := D j+R j (a j t)
  have hA (j : ι) : ContDiff ℝ n (A j) := contDiff_const.add ((R j).contDiff.comp (ha j))
  refine exists_uniform_smoothLinearEvolution_derivative_bounds A F u n data Aa Fa hC hAa hFa hData
    hA hF hu he hInv ?_ hFb
  intro j k hk hkn
  have ha' : ContDiffAt ℝ k (a j) 0 := (ha j |>.of_le (by exact_mod_cast hkn)).contDiffAt
  exact (norm_iteratedDeriv_affine_linear_le (R j) (D j) (a j) hk ha' (hR j)).trans (hab j k hk hkn)

end

end DufetelleMath.Analysis
