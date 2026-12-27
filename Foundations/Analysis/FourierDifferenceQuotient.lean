/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Fourier square summability from uniform bounds on translation differences. -/

open Filter
open scoped Topology BigOperators

namespace DufetelleMath.Analysis

/-- The squared Fourier multiplier of a real translation difference quotient. -/
noncomputable def fourierDifferenceQuotientSq (δ ω : ℝ) : ℝ :=
  ‖δ⁻¹ • (Complex.exp (δ • (ω • Complex.I)) - 1)‖ ^ 2

/-- At each Fourier frequency the squared difference multiplier converges
to the squared frequency, from both sides of zero. -/
theorem tendsto_fourierDifferenceQuotientSq (ω : ℝ) :
    Tendsto (fun δ => fourierDifferenceQuotientSq δ ω) (𝓝[≠] 0) (𝓝 (ω^2)) := by
  have h : HasDerivAt (fun δ : ℝ => δ • (ω • Complex.I)) (ω • Complex.I) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ω • Complex.I)
  have he : HasDerivAt (fun δ : ℝ => Complex.exp (δ • (ω • Complex.I))) (ω • Complex.I) 0 := by
    simpa only [zero_smul, Complex.exp_zero, one_mul] using h.cexp
  have ht := he.tendsto_slope_zero
  rw [show (ω^2 : ℝ) = ‖ω • Complex.I‖ ^ 2 by simp [Real.norm_eq_abs, sq_abs]]
  simpa only [fourierDifferenceQuotientSq, zero_add, zero_smul, Complex.exp_zero] using ht.norm.pow 2

/-- A Fourier translation moves each mode by at most the norm of the
translation times the absolute spatial frequency. -/
theorem norm_fourierTranslationDifference_le (δ ω : ℝ) :
    ‖Complex.exp (δ • (ω • Complex.I)) - 1‖ ≤ ‖δ‖ * ‖ω‖ := by
  have h : δ • (ω • Complex.I) = Complex.I * ((δ * ω : ℝ) : ℂ) := by
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [h, ← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The square of each difference multiplier is controlled by the square
of its spatial frequency. -/
theorem fourierDifferenceQuotientSq_le (δ ω : ℝ) : fourierDifferenceQuotientSq δ ω ≤ ω^2 := by
  by_cases hδ : δ = 0
  · simp [hδ, fourierDifferenceQuotientSq, sq_nonneg]
  have hh : ‖δ⁻¹‖ * ‖δ‖ = 1 := by rw [← norm_mul, inv_mul_cancel₀ hδ, norm_one]
  rw [fourierDifferenceQuotientSq, norm_smul, ← sq_abs ω]
  apply pow_le_pow_left₀ (by positivity)
  change ‖δ⁻¹‖ * ‖Complex.exp (δ • (ω • Complex.I)) - 1‖ ≤ ‖ω‖
  calc
    _ ≤ ‖δ⁻¹‖ * (‖δ‖ * ‖ω‖) := mul_le_mul_of_nonneg_left (norm_fourierTranslationDifference_le δ ω) (norm_nonneg _)
    _ = ‖ω‖ := by rw [← mul_assoc, hh, one_mul]

/-- A bound for the weighted square norms of Fourier differences gives the
same bound for the differentiated modes. The weights may include integrals
of squared time-dependent Fourier coefficients. -/
theorem fourierDerivative_summable_of_differenceQuotient_bound {ι : Type*}
    (frequency weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (B : ℝ)
    (hB : ∀ S : Finset ι, ∀ᶠ δ in 𝓝[≠] 0,
      ∑ i ∈ S, weight i * fourierDifferenceQuotientSq δ (frequency i) ≤ B) :
    Summable (fun i => weight i * frequency i ^ 2) ∧
      (∑' i, weight i * frequency i ^ 2) ≤ B := by
  have hpartial (S : Finset ι) : ∑ i ∈ S, weight i * frequency i ^ 2 ≤ B := by
    have ht : Tendsto (fun δ => ∑ i ∈ S, weight i * fourierDifferenceQuotientSq δ (frequency i))
        (𝓝[≠] 0) (𝓝 (∑ i ∈ S, weight i * frequency i ^ 2)) :=
      tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (tendsto_fourierDifferenceQuotientSq (frequency i)))
    exact le_of_tendsto ht (hB S)
  have hn : 0 ≤ fun i => weight i * frequency i ^ 2 := fun i => mul_nonneg (hw i) (sq_nonneg _)
  exact ⟨summable_of_sum_le hn hpartial, Real.tsum_le_of_sum_le hn hpartial⟩

end DufetelleMath.Analysis
