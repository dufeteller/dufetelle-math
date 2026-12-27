/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A small-norm exponential tail in a noncommutative Banach algebra. -/

open Finset NormedSpace

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- After retaining powers of index smaller than (k), the Taylor
tail is bounded by twice the norm majorant of the first omitted term. -/
theorem norm_exp_sub_partial_sum_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (x : A) (hx : ‖x‖ ≤ 1/2) (k : ℕ) :
    ‖NormedSpace.exp x-(∑ j ∈ range k, ((j.factorial:ℝ)⁻¹) • x^j)‖ ≤
      2*‖x‖^k/k.factorial := by
  let f := fun j : ℕ => ((j.factorial:ℝ)⁻¹) • x^j
  let g := fun j : ℕ => (‖x‖^k/k.factorial)*(1/2:ℝ)^j
  have hh := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hShift : NormedSpace.exp x-(∑ j ∈ range k, f j) = ∑' j, f (j+k) := by
    have h := hh.summable.sum_add_tsum_nat_add k
    rw [hh.tsum_eq] at h
    exact sub_eq_of_eq_add' h.symm
  have hg : Summable g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_left _
  have hMajor (j : ℕ) : ‖f (j+k)‖ ≤ g j := by
    have hm : (k.factorial:ℝ) ≤ (j+k).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left k j)
    have hpos : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hs : ‖x‖^(j+k) ≤ ‖x‖^k*(1/2:ℝ)^j := by
      rw [pow_add,mul_comm (‖x‖^j)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx j) (by positivity)
    dsimp only [f,g]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) ((norm_pow_le x (j+k)).trans hs) hpos hm
  rw [hShift]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hMajor hg)).trans ?_
  refine (Summable.tsum_le_tsum hMajor
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hMajor hg) hg).trans_eq ?_
  dsimp only [g]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

/-- Exact rescaling by powers of two before taking a matrix exponential
is recovered by the same number of squarings. -/
theorem exp_pow_two_rescale {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) (m : ℕ) :
    NormedSpace.exp x = (NormedSpace.exp (((2:ℝ)^m)⁻¹ • x))^(2^m) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul (R := ℝ),Nat.cast_pow,Nat.cast_ofNat,
    smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

/-- Propagating an interval radius through squaring uses only the norm
bounds on the two represented matrices. -/
theorem norm_square_sub_square_le {A : Type*} [NormedRing A] (x y : A) :
    ‖x^2-y^2‖ ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  have he : x^2-y^2 = x*(x-y)+(x-y)*y := by
    simp only [pow_two,mul_sub,sub_mul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

/-- An initial power-series error can be propagated through repeated
squaring with a geometric bound, when the initial matrix norms are bounded. -/
theorem norm_power_two_sub_le {A : Type*} [NormedRing A] [NormOneClass A]
    (x y : A) {R : ℝ} (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (m : ℕ) :
    ‖x^(2^m)-y^(2^m)‖ ≤ (2:ℝ)^m*R^(2^m-1)*‖x-y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul]
    refine (norm_square_sub_square_le _ _).trans ?_
    have hX : ‖x^(2^m)‖ ≤ R^(2^m) :=
      (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    have hY : ‖y^(2^m)‖ ≤ R^(2^m) :=
      (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
    have h := mul_le_mul (add_le_add hX hY) ih (norm_nonneg _) (by positivity)
    refine h.trans_eq ?_
    have hPos : 0 < (2:ℕ)^m := by positivity
    have he : (2:ℕ)^m*2-1 = 2^m+(2^m-1) := by omega
    rw [he,pow_add,pow_succ (2:ℝ)]
    ring

end DufetelleMath.Analysis
