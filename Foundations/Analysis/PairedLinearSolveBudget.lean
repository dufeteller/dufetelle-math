/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Prod

/-! Norm bounds for a triangular two-space linear solve. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The diagonal maps and the one-way coupling give the norm bound of the
paired inverse on common source data. -/
theorem norm_pairedLinearSolve_le
    {F G₀ G₁ Y₀ Y₁ U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (E₀ : Y₀ →L[ℝ] G₀) (E₁ : Y₁ →L[ℝ] G₁)
    (F₀ : F →L[ℝ] Y₀) (F₁ : F →L[ℝ] Y₁) (R : U →L[ℝ] Y₁) (I : G₀ →L[ℝ] U)
    {B₀ B₁ L₀ L₁ K : ℝ} (hE₀ : ‖E₀‖ ≤ B₀) (hE₁ : ‖E₁‖ ≤ B₁) (hF₀ : ‖F₀‖ ≤ L₀)
    (hF₁ : ‖F₁‖ ≤ L₁) (hR : ‖R‖ ≤ K) (hI : ‖I‖ ≤ 1) :
    let A := E₀.comp F₀
    let B := E₁.comp (F₁+(R.comp I).comp A)
    ‖A.prod B‖ ≤ max (B₀*L₀) (B₁*(L₁+K*(B₀*L₀))) := by
  intro A B
  have hB₀ : 0 ≤ B₀ := (norm_nonneg E₀).trans hE₀
  have hB₁ : 0 ≤ B₁ := (norm_nonneg E₁).trans hE₁
  have hK : 0 ≤ K := (norm_nonneg R).trans hR
  have hA : ‖A‖ ≤ B₀*L₀ := (E₀.opNorm_comp_le F₀).trans (mul_le_mul hE₀ hF₀ (norm_nonneg F₀) hB₀)
  have hC : ‖R.comp I‖ ≤ K := (R.opNorm_comp_le I).trans
    ((mul_le_mul hR hI (norm_nonneg I) hK).trans_eq (mul_one K))
  have hB : ‖B‖ ≤ B₁*(L₁+K*(B₀*L₀)) := by
    refine (E₁.opNorm_comp_le (F₁+(R.comp I).comp A)).trans (mul_le_mul hE₁ ?_ (norm_nonneg _) hB₁)
    exact (norm_add_le _ _).trans (add_le_add hF₁
      (((R.comp I).opNorm_comp_le A).trans (mul_le_mul hC hA (norm_nonneg _) hK)))
  rw [ContinuousLinearMap.opNorm_prod]
  exact max_le_max hA hB

end DufetelleMath.Analysis
