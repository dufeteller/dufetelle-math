/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Bounds on successive derivatives of a smooth linear equation. -/

open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The order-zero inverse estimate controls each price derivative by the
load derivative and the lower-order solution derivatives. -/
theorem norm_iteratedDeriv_solution_of_linear_eq (A : ℝ → X →L[ℝ] Y) (F : ℝ → Y) (u : ℝ → X)
    (n : ℕ) (d : ℝ) (hA : ContDiff ℝ n A) (hF : ContDiff ℝ n F) (hu : ContDiff ℝ n u)
    (he : ∀ t, A t (u t) = F t) {C : ℝ} (hC : 0 ≤ C) (hInv : ∀ x, ‖x‖ ≤ C*‖A d x‖) :
    ‖iteratedDeriv n u d‖ ≤ C*(‖iteratedDeriv n F d‖+
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * ‖iteratedDeriv (i+1) A d‖ *
        ‖iteratedDeriv (n-(i+1)) u d‖) := by
  let B (t : ℝ) := A d-A t
  let G (t : ℝ) := B t (u t)
  have hB : ContDiff ℝ n B := contDiff_const.sub hA
  have hG : ContDiff ℝ n G := hB.clm_apply hu
  have hEq : (A d : X → Y) ∘ u = fun t => F t+G t := by
    funext t
    change A d (u t) = F t+(A d-A t) (u t)
    rw [← he t,sub_apply,add_sub_cancel]
  have hLeft : iteratedDeriv n ((A d : X → Y) ∘ u) d = A d (iteratedDeriv n u d) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [(A d).iteratedFDeriv_comp_left hu.contDiffAt (show (n : ℕ∞ω) ≤ n from le_rfl)]
    rfl
  have hRight : A d (iteratedDeriv n u d) = iteratedDeriv n F d+iteratedDeriv n G d := by
    rw [← hLeft,hEq]
    exact iteratedDeriv_add hF.contDiffAt hG.contDiffAt
  have hGnorm := norm_iteratedFDeriv_clm_apply hB hu d (show (n : ℕ∞ω) ≤ n from le_rfl)
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hGnorm
  rw [Finset.sum_range_succ'] at hGnorm
  have hB₀ : iteratedDeriv 0 B d = 0 := by simp [B]
  rw [hB₀,norm_zero,mul_zero,zero_mul,add_zero] at hGnorm
  have hGen (i : ℕ) : iteratedDeriv (i+1) B d = -iteratedDeriv (i+1) A d :=
    (iteratedDeriv_const_sub (f := A) (x := d) (Nat.zero_lt_succ i) (A d)).trans
      (iteratedDeriv_neg (i+1) A d)
  simp_rw [hGen,norm_neg] at hGnorm
  exact (hInv (iteratedDeriv n u d)).trans (mul_le_mul_of_nonneg_left
    (hRight.symm ▸ ((norm_add_le _ _).trans (add_le_add le_rfl hGnorm))) hC)

end DufetelleMath.Analysis
