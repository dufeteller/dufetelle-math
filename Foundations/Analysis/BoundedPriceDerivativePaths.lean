/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedPriceDerivativeContinuity
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-! Build bounded continuous price derivative paths from a common spatial derivative budget. -/

open Set
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- Strong time continuity of the original path and bounded spatial derivatives
through order `n+2` produce a continuous bounded price jet through order `n+1`. -/
theorem exists_boundedContinuousPriceDerivativePaths {Θ : Type*} [TopologicalSpace Θ]
    (f : C(Θ,BoundedContinuousFunction ℝ ℝ)) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hSmooth : ∀ t, ContDiff ℝ (n+2 : ℕ) (f t : ℝ → ℝ))
    (hBound : ∀ k ≤ n+2, ∀ t x, ‖iteratedDeriv k (f t : ℝ → ℝ) x‖ ≤ M) :
    ∃ b : ℕ → C(Θ,BoundedContinuousFunction ℝ ℝ), b 0 = f ∧
      (∀ k ≤ n+1, ∀ t x, b k t x = iteratedDeriv k (f t : ℝ → ℝ) x) ∧
      (∀ k ≤ n+1, ∀ t, ‖b k t‖ ≤ M) ∧
      (∀ k ≤ n, ∀ t x, HasDerivAt (b k t : ℝ → ℝ) (b (k+1) t x) x) ∧
      ∀ k ≤ n, ∀ t x y, ‖b (k+1) t x-b (k+1) t y‖ ≤ M*|x-y| := by
  let B := BoundedContinuousFunction ℝ ℝ
  let g (i : ℕ) (t : Θ) : B :=
    BoundedContinuousFunction.ofNormedAddCommGroup (iteratedDeriv (min i (n+1)) (f t : ℝ → ℝ))
      ((hSmooth t).continuous_iteratedDeriv _ (by exact_mod_cast (min_le_right i (n+1)).trans (Nat.le_succ (n+1))))
      M (hBound _ ((min_le_right i (n+1)).trans (Nat.le_succ (n+1))) t)
  have he (k : ℕ) (hk : k ≤ n+1) (t : Θ) : (g k t : ℝ → ℝ) = iteratedDeriv k (f t : ℝ → ℝ) := by
    change iteratedDeriv (min k (n+1)) (f t : ℝ → ℝ) = _
    rw [min_eq_left hk]
  have hDeriv (k : ℕ) (hk : k ≤ n) (t : Θ) (x : ℝ) :
      HasDerivAt (g k t : ℝ → ℝ) (g (k+1) t x) x := by
    rw [he k (hk.trans (Nat.le_succ n)) t,he (k+1) (Nat.succ_le_succ hk) t,iteratedDeriv_succ]
    exact ((hSmooth t).differentiable_iteratedDeriv k (by exact_mod_cast (hk.trans_lt (by omega : n < n+2))) x).hasDerivAt
  have hLip (k : ℕ) (hk : k ≤ n) (t : Θ) (x y : ℝ) :
      ‖g (k+1) t x-g (k+1) t y‖ ≤ M*|x-y| := by
    rw [he (k+1) (Nat.succ_le_succ hk) t,← Real.norm_eq_abs]
    have hp := (hSmooth t).differentiable_iteratedDeriv (k+1) (by exact_mod_cast (show k+1 < n+2 by omega))
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ)) (fun z _ => hp z) _ (convex_univ) (mem_univ y) (mem_univ x)
    intro z _
    rw [← iteratedDeriv_succ]
    exact hBound (k+2) (by omega) t z
  have hg₀ : g 0 = f := by
    funext t
    apply BoundedContinuousFunction.ext
    intro x
    exact (congrFun (he 0 (Nat.zero_le _) t) x).trans (congrFun (iteratedDeriv_zero (f := (f t : ℝ → ℝ))) x)
  have hCont (k : ℕ) : k ≤ n+1 → Continuous (g k) := by
    induction k with
    | zero => intro _; rw [hg₀]; exact f.continuous
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      exact continuous_boundedPriceProfile_derivative (g k) (g (k+1)) (ih (Nat.le_of_succ_le hk))
        (hDeriv k hk') hM (hLip k hk')
  let b (k : ℕ) : C(Θ,B) := ⟨g (min k (n+1)),hCont _ (min_le_right _ _)⟩
  have hEq (k : ℕ) (hk : k ≤ n+1) : (b k : Θ → B) = g k := by
    change g (min k (n+1)) = g k
    rw [min_eq_left hk]
  refine ⟨b,ContinuousMap.ext (fun t => (congrFun (hEq 0 (Nat.zero_le _)) t).trans (congrFun hg₀ t)),?_,?_,?_,?_⟩
  · intro k hk t x
    exact (congrArg (fun z : B => z x) (congrFun (hEq k hk) t)).trans (congrFun (he k hk t) x)
  · intro k hk t
    rw [show b k t = g k t from congrFun (hEq k hk) t]
    exact (BoundedContinuousFunction.norm_le hM).mpr (fun x =>
      (congrArg norm (congrFun (he k hk t) x)).le.trans (hBound k (hk.trans (Nat.le_succ _)) t x))
  · intro k hk t x
    simp only [show b k t = g k t from congrFun (hEq k (hk.trans (Nat.le_succ n))) t,
      show b (k+1) t = g (k+1) t from congrFun (hEq (k+1) (Nat.succ_le_succ hk)) t]
    exact hDeriv k hk t x
  · intro k hk t x y
    rw [show b (k+1) t = g (k+1) t from congrFun (hEq (k+1) (Nat.succ_le_succ hk)) t]
    exact hLip k hk t x y

end DufetelleMath.Analysis
