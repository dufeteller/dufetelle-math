/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReciprocal

/-! Uniform continuity in the price norm of each classical price derivative along a time path. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : Θ → ℝ → ℝ}
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "dx[" a "]" => fun t => deriv ((a) t)

/-- All the specified derivatives vary continuously in time in the uniform
norm on the entire price line. -/
def HasCIRUniformPricePath (n : ℕ) (f : Θ → ℝ → ℝ) : Prop :=
  (∀ k ≤ n, ∃ A : C(Θ,U), ∀ t x, A t x = iteratedDeriv k (f t) x) ∧
  ∀ k < n, ∀ t, Differentiable ℝ (iteratedDeriv k (f t))

theorem HasCIRUniformPricePath.value (h : HasCIRUniformPricePath n f) :
    ∃ A : C(Θ,U), ∀ t x, A t x = f t x := by
  simpa only [iteratedDeriv_zero] using h.1 0 (Nat.zero_le _)

theorem HasCIRUniformPricePath.lower (h : HasCIRUniformPricePath (n+1) f) :
    HasCIRUniformPricePath n f :=
  ⟨fun k hk => h.1 k (Nat.le_succ_of_le hk),fun k hk => h.2 k (Nat.lt_succ_of_lt hk)⟩

theorem HasCIRUniformPricePath.differentiable (h : HasCIRUniformPricePath (n+1) f)
    (t : Θ) : Differentiable ℝ (f t) := by
  simpa only [iteratedDeriv_zero] using h.2 0 (Nat.zero_lt_succ _) t

theorem HasCIRUniformPricePath.priceDeriv (h : HasCIRUniformPricePath (n+1) f) :
    HasCIRUniformPricePath n (dx[f]) := by
  constructor
  · intro k hk
    simpa only [iteratedDeriv_succ'] using h.1 (k+1) (Nat.succ_le_succ hk)
  · intro k hk
    simpa only [iteratedDeriv_succ'] using h.2 (k+1) (Nat.succ_lt_succ hk)

theorem hasCIRUniformPricePath_zero (A : C(Θ,U)) (ha : ∀ t x, A t x = f t x) :
    HasCIRUniformPricePath 0 f := by
  refine ⟨fun k hk => ?_,fun k hk => (Nat.not_lt_zero k hk).elim⟩
  rw [Nat.eq_zero_of_le_zero hk]
  exact ⟨A,fun t x => by rw [iteratedDeriv_zero,ha]⟩

theorem hasCIRUniformPricePath_succ (A : C(Θ,U)) (ha : ∀ t x, A t x = f t x)
    (hd : ∀ t, Differentiable ℝ (f t)) (h : HasCIRUniformPricePath n (dx[f])) :
    HasCIRUniformPricePath (n+1) f := by
  constructor
  · rintro (_|k) hk
    · exact (hasCIRUniformPricePath_zero A ha).1 0 le_rfl
    · simpa only [iteratedDeriv_succ'] using h.1 k (Nat.le_of_succ_le_succ hk)
  · rintro (_|k) hk
    · simpa only [iteratedDeriv_zero] using hd
    · simpa only [iteratedDeriv_succ'] using h.2 k (Nat.lt_of_succ_lt_succ hk)

end DufetelleMath.MathematicalFinance
