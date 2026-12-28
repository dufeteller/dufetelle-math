/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.EuclideanQuoteGridBudget
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! From invertible weighted grid rows to one actual quoted strike in each zone. -/

open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Fintype (K i)]

/-- Expansion in all rows identifies the determinant of their weighted
sums with a sum of determinants of individual selections. -/
theorem det_weightedQuoteRows (v : ∀ i, K i → ι → ℝ) (w : ∀ i, K i → ℝ) :
    let M : Matrix ι ι ℝ := Matrix.of fun i => ∑ k, w i k • v i k
    M.det = ∑ k : ∀ i, K i, (∏ i, w i (k i))*(Matrix.of fun i => v i (k i)).det := by
  classical
  intro M
  let det := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap
  change det (fun i => ∑ k, w i k • v i k) = ∑ k : ∀ i, K i, (∏ i, w i (k i))*det (fun i => v i (k i))
  rw [det.map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact det.map_smul_univ (fun i => w i (k i)) (fun i => v i (k i))

/-- A nonzero weighted determinant gives a full-rank choice of one quoted
strike per row, including when some of the weights vanish or are negative. -/
theorem exists_individual_gridRows_det_ne_zero (v : ∀ i, K i → ι → ℝ) (w : ∀ i, K i → ℝ)
    (hM : (Matrix.of fun i => ∑ k, w i k • v i k).det ≠ 0) :
    ∃ k : ∀ i, K i, (Matrix.of fun i => v i (k i)).det ≠ 0 := by
  classical
  by_contra! h
  apply hM
  rw [det_weightedQuoteRows]
  exact Finset.sum_eq_zero fun k _ => by rw [h k,mul_zero]

/-- The quantitative strike grid criterion preserves rank of the weighted
matrix and therefore selects individual full-rank rows in the grid. -/
theorem exists_individual_gridRows_of_spectral_budget (v : ∀ i, K i → ι → ℝ) (w : ∀ i, K i → ℝ)
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (W : ι → ℝ) {d L : ℝ}
    (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hrow : ∀ i x, |Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i => ∑ k, w i k • v i k) x i-A x i|
      ≤ d*L*W i*‖x‖)
    (hGrid : ‖A.symm.toContinuousLinearMap‖*(d*L*Real.sqrt (∑ i, (W i)^2)) < 1) :
    ∃ k : ∀ i, K i, (Matrix.of fun i => v i (k i)).det ≠ 0 := by
  let M : Matrix ι ι ℝ := Matrix.of fun i => ∑ k, w i k • v i k
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let B := Φ M
  have hS : Real.sqrt (∑ i, (d*L*W i)^2) = d*L*Real.sqrt (∑ i, (W i)^2) := by
    rw [show (∑ i, (d*L*W i)^2) = (d*L)^2*(∑ i, (W i)^2) by simp only [mul_pow,Finset.mul_sum],
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg hd hL)]
  have hBudget : ‖A.symm.toContinuousLinearMap‖*Real.sqrt (∑ i, (d*L*W i)^2) < 1 :=
    (congrArg (‖A.symm.toContinuousLinearMap‖ * ·) hS).le.trans_lt hGrid
  obtain ⟨E,hE⟩ := isInvertible_euclideanQuoteGrid_of_row_bounds A B (fun i => d*L*W i) hrow hBudget
  have hUnit : IsUnit B := by
    refine ⟨⟨E.toContinuousLinearMap,E.symm.toContinuousLinearMap,?_,?_⟩,hE⟩
    · exact ContinuousLinearMap.ext (fun x => E.apply_symm_apply x)
    · exact ContinuousLinearMap.ext (fun x => E.symm_apply_apply x)
  have hMatrix : IsUnit M := by
    have h := hUnit.map Φ.symm.toMonoidHom
    change IsUnit (Φ.symm (Φ M)) at h
    exact (Φ.symm_apply_apply M) ▸ h
  exact exists_individual_gridRows_det_ne_zero v w ((Matrix.isUnit_iff_isUnit_det M).mp hMatrix).ne_zero

end DufetelleMath.MathematicalFinance
