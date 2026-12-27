/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! A factorial moment bound sums to the geometric exponential budget. -/

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- Khasminskii's summation step. Factorial bounds on the moments of a
nonnegative occupation functional imply a geometric exponential bound. -/
theorem lintegral_exp_le_of_factorial_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℝ≥0) (hF : Measurable F) (C : ℝ≥0)
    (hMom : ∀ n : ℕ, (∫⁻ ω, (F ω : ℝ≥0∞)^n ∂μ) ≤ (n.factorial:ℝ≥0∞)*(C:ℝ≥0∞)^n) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω)) ∂μ) ≤ (1-(C:ℝ≥0∞))⁻¹ := by
  let a := fun n : ℕ => (n.factorial:ℝ≥0∞)⁻¹
  have hCoeff (n : ℕ) (ω : Ω) : ENNReal.ofReal (((n.factorial:ℝ)⁻¹)*(F ω:ℝ)^n) =
      a n*(F ω:ℝ≥0∞)^n := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos]
    · simp [a,ENNReal.ofReal_natCast]
    · positivity
  have hExp (ω : Ω) : ENNReal.ofReal (Real.exp (F ω)) = ∑' n, a n*(F ω:ℝ≥0∞)^n := by
    rw [Real.exp_eq_exp_ℝ]
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (F ω:ℝ)
    simp only [smul_eq_mul] at h
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
    exact tsum_congr fun n => hCoeff n ω
  simp_rw [hExp]
  have hMeas (n : ℕ) : Measurable (fun ω => (F ω:ℝ≥0∞)^n) := hF.coe_nnreal_ennreal.pow_const n
  rw [lintegral_tsum (fun n => ((hMeas n).const_mul (a n)).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hMeas _)]
  rw [← ENNReal.tsum_geometric]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hFac : (n.factorial:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  calc
    _ ≤ a n*((n.factorial:ℝ≥0∞)*(C:ℝ≥0∞)^n) :=
      mul_le_mul_of_nonneg_left (hMom n) zero_le
    _ = _ := by
      rw [← mul_assoc]
      dsimp only [a]
      rw [ENNReal.inv_mul_cancel hFac (by simp),one_mul]

end DufetelleMath.Probability
