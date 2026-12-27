/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A spectral budget for strike-grid quantization of finitely many quote rows. -/

open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι : Type*} [Fintype ι]
local notation "H" => EuclideanSpace ℝ ι

/-- Euclidean aggregation of per-row perturbation estimates gives the
spectral operator norm bound on the resulting quote perturbation. -/
theorem euclidean_opNorm_le_of_row_bounds (D : H →L[ℝ] H) (ε : ι → ℝ)
    (hD : ∀ i x, |D x i| ≤ ε i*‖x‖) :
    ‖D‖ ≤ Real.sqrt (∑ i, (ε i)^2) := by
  let B := ∑ i, (ε i)^2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg (ε i)
  apply ContinuousLinearMap.opNorm_le_bound D (Real.sqrt_nonneg B)
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt hB]
  calc
    _ ≤ ∑ i, (ε i*‖x‖)^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hD i x) 2
    _ = _ := by simp only [mul_pow,B,Finset.sum_mul]

/-- The perturbed quote matrix is an invertible linear response if the
aggregate row error is smaller than the reciprocal norm of the inverse. -/
theorem isInvertible_euclideanQuoteGrid_of_row_bounds (A : H ≃L[ℝ] H) (B : H →L[ℝ] H) (ε : ι → ℝ)
    (hrow : ∀ i x, |B x i-A x i| ≤ ε i*‖x‖)
    (hGrid : ‖A.symm.toContinuousLinearMap‖*Real.sqrt (∑ i, (ε i)^2) < 1) : B.IsInvertible := by
  let D := B-A.toContinuousLinearMap
  let C := Real.sqrt (∑ i, (ε i)^2)
  have hD : ‖D‖ ≤ C := euclidean_opNorm_le_of_row_bounds D ε hrow
  have hker : ∀ x : H, B x = 0 → x = 0 := by
    intro x hx
    have he : D x = -A x := by
      change B x-A x = _
      rw [hx,zero_sub]
    have he' : A.symm (-D x) = x := by rw [he,neg_neg,A.symm_apply_apply]
    have hb : ‖x‖ ≤ (‖A.symm.toContinuousLinearMap‖*C)*‖x‖ := calc
      _ = ‖A.symm (-D x)‖ := congrArg norm he'.symm
      _ ≤ ‖A.symm.toContinuousLinearMap‖*‖-D x‖ := A.symm.toContinuousLinearMap.le_opNorm (-D x)
      _ = ‖A.symm.toContinuousLinearMap‖*‖D x‖ := by rw [norm_neg]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD x) (norm_nonneg _)
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    by_contra! h
    have hc := mul_lt_mul_of_pos_right hGrid h
    exact (not_lt_of_ge hb) (by rwa [one_mul] at hc)
  have hi : Function.Injective B := by
    intro x y he
    apply sub_eq_zero.mp (hker (x-y) _)
    exact (B.map_sub x y).trans (sub_eq_zero.mpr he)
  have hs : Function.Surjective B := (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs),rfl⟩

end DufetelleMath.Analysis
