/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.StrikeGridWeightedRows

/-! Quantitative selection of individual strikes from a rounded finite grid. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Fintype (K i)]
local notation "H" => EuclideanSpace ℝ ι

/-- Rounding each row in its own zone preserves the full rank of the
weighted score matrix, and yields an individual grid quote per zone. -/
theorem exists_individual_gridStrikes_of_rounding
    (μ : Measure ℝ) (u : ι → ℝ → H) (w : ι → ℝ → ℝ) (grid : ∀ i, K i → ℝ)
    (select : ∀ i, ℝ → K i) (A : H ≃L[ℝ] H) {d L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hCells : ∀ i j, MeasurableSet {k | select i k = j}) (hw : ∀ i, Integrable (w i) μ)
    (hLip : ∀ i k l, ‖u i k-u i l‖ ≤ L*|k-l|)
    (hRound : ∀ i, ∀ᵐ k ∂μ, w i k ≠ 0 → |grid i (select i k)-k| ≤ d)
    (h₀ : ∀ i, Integrable (fun k => w i k • u i k) μ)
    (h₁ : ∀ i, Integrable (fun k => w i k • u i (grid i (select i k))) μ)
    (hA : ∀ i x, A x i = ⟪(∫ k, w i k • u i k ∂μ),x⟫_ℝ)
    (hGrid : ‖A.symm.toContinuousLinearMap‖*(d*L*Real.sqrt (∑ i, (∫ k, |w i k| ∂μ)^2)) < 1) :
    ∃ k : ∀ i, K i, (Matrix.of fun i j => u i (grid i (k i)) j).det ≠ 0 := by
  let r (i : ι) (k : K i) : H := u i (grid i k)
  let W (i : ι) (j : K i) := ∫ k in {k | select i k = j}, w i k ∂μ
  let I₀ (i : ι) := ∫ k, w i k • u i k ∂μ
  let I₁ (i : ι) := ∫ k, w i k • r i (select i k) ∂μ
  let v (i : ι) (k : K i) (j : ι) := r i k j
  let M : Matrix ι ι ℝ := Matrix.of fun i => ∑ k, W i k • v i k
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hI (i : ι) : I₁ i = ∑ k, W i k • r i k :=
    integral_roundedStrikeRow_eq_sum (w i) (hw i) (select i) (r i) (hCells i)
  have hM (i j : ι) : M i j = I₁ i j := by
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ) j
    have he := congrArg (fun y : H => L y) (hI i)
    rw [map_sum] at he
    simp only [map_smul] at he
    change I₁ i j = ∑ k, W i k • r i k j at he
    exact (Finset.sum_apply j _ _).trans he.symm
  have hB (i : ι) (x : H) : B x i = ⟪I₁ i,x⟫_ℝ := by
    rw [show (B x).ofLp = Matrix.mulVec M x.ofLp from Matrix.ofLp_toEuclideanCLM M x]
    simp only [Matrix.mulVec,dotProduct,PiLp.inner_apply,Real.inner_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * x j) (hM i j)
  have hDiff (i : ι) : ‖I₁ i-I₀ i‖ ≤ (d*L)*(∫ k, |w i k| ∂μ) :=
    norm_roundedStrikeRow_sub_le (u i) (w i) (fun k => grid i (select i k)) hL
      (hw i) (hLip i) (hRound i) (h₀ i) (h₁ i)
  have hrow (i : ι) (x : H) : |B x i-A x i| ≤ d*L*(∫ k, |w i k| ∂μ)*‖x‖ := by
    rw [hB,hA,← inner_sub_left]
    exact (abs_real_inner_le_norm (I₁ i-I₀ i) x).trans
      (mul_le_mul_of_nonneg_right (hDiff i) (norm_nonneg x))
  exact exists_individual_gridRows_of_spectral_budget v W A (fun i => ∫ k, |w i k| ∂μ) hd hL hrow hGrid

end DufetelleMath.MathematicalFinance
