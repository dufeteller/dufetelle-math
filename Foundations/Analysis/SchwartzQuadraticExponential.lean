/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fast decay for exponentials with temperate exponents and a negative quadratic bound. -/

open scoped ContDiff SchwartzMap Nat

namespace DufetelleMath.Analysis

noncomputable section

private theorem gaussian_decay_uniform (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r → (1 + r)^m * Real.exp (-c*r^2) ≤ B := by
  let K := (m ! : ℝ) / c^m
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨(2 : ℝ)^m * max 1 K, by positivity, fun r hr => ?_⟩
  by_cases h : r ≤ 1
  · have hp : (1+r)^m ≤ (2 : ℝ)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have he : Real.exp (-c*r^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg r)])
    exact mul_le_mul hp (he.trans (le_max_left _ _)) (Real.exp_nonneg _) (by positivity)
  · have hr1 : 1 ≤ r := (lt_of_not_ge h).le
    have hk : 1+r ≤ 2*r := by linarith
    have h := Real.pow_div_factorial_le_exp (c*r^2) (mul_nonneg hc.le (sq_nonneg r)) m
    have hf : 0 < (m ! : ℝ) := by positivity
    have h' := (div_le_iff₀ hf).mp h
    have hex : Real.exp (-c*r^2) * (c*r^2)^m ≤ (m ! : ℝ) := by
      have H := mul_le_mul_of_nonneg_left h' (Real.exp_nonneg (-c*r^2))
      rw [show -c*r^2 = -(c*r^2) by ring, Real.exp_neg, ← mul_assoc,
        inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] at H
      rw [show -c*r^2 = -(c*r^2) by ring, Real.exp_neg]
      exact H
    have hpk : r^(2*m) * Real.exp (-c*r^2) ≤ K := by
      apply (le_div_iff₀ (pow_pos hc _)).mpr
      rw [mul_pow] at hex
      rw [pow_mul]
      calc
        (r^2)^m * Real.exp (-c*r^2) * c^m = Real.exp (-c*r^2) * (c^m * (r^2)^m) := by ring
        _ ≤ _ := hex
    calc
      _ ≤ (2*r)^m * Real.exp (-c*r^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (Real.exp_nonneg _)
      _ = 2^m * (r^m * Real.exp (-c*r^2)) := by rw [mul_pow, mul_assoc]
      _ ≤ 2^m * (r^(2*m) * Real.exp (-c*r^2)) := by
        gcongr
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpk.trans (le_max_right _ _)) (by positivity)

/-- The real exponential of a temperate function with a negative quadratic
upper bound is Schwartz. -/
def schwartzExpOfQuadraticUpperBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : f.HasTemperateGrowth) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ x, f x ≤ -c * ‖x‖^2) : 𝓢(E, ℝ) where
  toFun := Real.exp ∘ f
  smooth' := Real.contDiff_exp.comp hf.1
  decay' := by
    intro k n
    obtain ⟨d, C, hC, hD⟩ := hf.norm_iteratedFDeriv_le_uniform n
    let M := max 1 C
    have hM : 1 ≤ M := le_max_left _ _
    obtain ⟨B, hB, hdec⟩ := gaussian_decay_uniform (k + d*n) hc
    refine ⟨(n ! : ℝ) * M^n * B, fun x => ?_⟩
    let D := M * (1 + ‖x‖)^d
    have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ h1)
    have hcomp := norm_iteratedFDeriv_comp_le (n := n) (N := ∞) (g := Real.exp) (f := f)
      Real.contDiff_exp hf.1 (by simp) x (C := Real.exp (f x)) (D := D) ?_ ?_
    · have hm : ‖x‖^k ≤ (1+‖x‖)^k :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      have he : Real.exp (f x) ≤ Real.exp (-c*‖x‖^2) := Real.exp_le_exp.mpr (hquad x)
      calc
        _ ≤ (1+‖x‖)^k * ((n ! : ℝ) * Real.exp (-c*‖x‖^2) * D^n) := by
          gcongr
          exact hcomp.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
        _ = (n ! : ℝ) * M^n * ((1+‖x‖)^(k+d*n) * Real.exp (-c*‖x‖^2)) := by
          rw [pow_add, pow_mul]
          dsimp only [D]
          rw [mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdec _ (norm_nonneg _)) (by positivity)
    · intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
    · intro i hi hin
      calc
        _ ≤ C * (1 + ‖x‖)^d := hD i hin x
        _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ D^i := le_self_pow₀ hD1 (by omega)

end
end DufetelleMath.Analysis
