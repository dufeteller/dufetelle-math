/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Ring.GeomSum

/-! Positivity, mass and off-origin bounds for the Fejér kernel. -/

open AddCircle Complex MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {T : ℝ} [Fact (0 < T)]

/-- The nonnegative Fejér kernel relative to normalized Haar measure. -/
noncomputable def addCircleFejerKernel (N : ℕ) (x : AddCircle T) : ℝ :=
  ‖∑ k ∈ Finset.range N, fourier (k : ℤ) x‖^2/N

omit [Fact (0 < T)] in
/-- Fejér smoothing uses a nonnegative integrand. -/
theorem addCircleFejerKernel_nonneg (N : ℕ) (x : AddCircle T) : 0 ≤ addCircleFejerKernel N x := by
  dsimp only [addCircleFejerKernel]
  positivity

omit [Fact (0 < T)] in
/-- The expanded Fejér kernel is a finite sum indexed by pairs of frequencies. -/
theorem ofReal_addCircleFejerKernel_eq_pair_sum (N : ℕ) (x : AddCircle T) :
    (addCircleFejerKernel N x : ℂ) =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, fourier ((k : ℤ)-(l : ℤ)) x)/(N : ℂ) := by
  rw [addCircleFejerKernel,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,← Complex.mul_conj']
  congr 1
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [sub_eq_add_neg,fourier_add,fourier_neg]

private theorem integral_fourier_haar (k : ℤ) :
    (∫ x : AddCircle T, fourier k x ∂haarAddCircle) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · rw [ite_eq_right hk]
    exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (fourier_add_half_inv_index hk (Fact.out : 0 < T))

/-- The normalized kernel integrates to one whenever the degree is positive. -/
theorem integral_addCircleFejerKernel (N : ℕ) (hN : 0 < N) :
    (∫ x : AddCircle T, addCircleFejerKernel N x ∂haarAddCircle) = 1 := by
  have h : (∫ x : AddCircle T, (addCircleFejerKernel N x : ℂ) ∂haarAddCircle) = 1 := by
    simp_rw [ofReal_addCircleFejerKernel_eq_pair_sum]
    rw [integral_div]
    have hIn (k l : ℕ) : Integrable (fun x : AddCircle T => fourier ((k : ℤ)-(l : ℤ)) x) haarAddCircle :=
      (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hIn k l)]
    simp_rw [integral_finsetSum _ (fun l _ => hIn _ l),integral_fourier_haar,sub_eq_zero,Int.natCast_inj]
    have hS (k : ℕ) (hk : k ∈ Finset.range N) :
        (∑ l ∈ Finset.range N, if k = l then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        exact ite_eq_right hl.symm
      · intro h
        exact (h hk).elim
    rw [Finset.sum_congr rfl hS]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat,one_mul,mul_one,Complex.ofReal_one]
    exact div_self (by exact_mod_cast hN.ne')
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal,Complex.ofReal_one] using h

omit [Fact (0 < T)] in
private theorem fourier_nat_eq_pow (k : ℕ) (x : AddCircle T) :
    fourier (k : ℤ) x = (fourier 1 x)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]

/-- Away from the origin, the geometric sum gives the sharp elementary
budget `4/(N ε²)` for the positive Fejér kernel. -/
theorem addCircleFejerKernel_le_of_sep (N : ℕ) (hN : 0 < N) (x : AddCircle T)
    {ε : ℝ} (hε : 0 < ε) (hx : ε ≤ ‖fourier 1 x-1‖) :
    addCircleFejerKernel N x ≤ 4/((N : ℝ)*ε^2) := by
  let w := fourier (1 : ℤ) x
  let S := ∑ k ∈ Finset.range N, w^k
  have hw : ‖w‖ = 1 := Circle.norm_coe _
  have hD : ‖S‖*ε ≤ 2 := by
    calc
      _ ≤ ‖S‖*‖w-1‖ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖w^N-1‖ := by rw [← norm_mul,geom_sum_mul]
      _ ≤ ‖w^N‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = _ := by simp [norm_pow,hw]; norm_num
  have hS : ‖S‖ ≤ 2/ε := (le_div_iff₀ hε).mpr hD
  simp only [addCircleFejerKernel,fourier_nat_eq_pow]
  change ‖S‖^2/(N : ℝ) ≤ _
  calc
    _ ≤ (2/ε)^2/(N : ℝ) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS 2) (Nat.cast_nonneg _)
    _ = _ := by field_simp [hε.ne',show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']; ring

end DufetelleMath.Analysis
