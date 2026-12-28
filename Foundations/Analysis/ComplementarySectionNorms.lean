/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ComplementaryTimeGraphEquiv

/-! Norms of the paired graph projections and their reconstruction. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X X₀ X₁ Y Y₀ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- The Bochner time graph map is bounded by the maximum of the two
underlying projection or section bounds. -/
theorem norm_zeroTraceTimeGraphMap_le (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀) (a : ℝ)
    (P : X →L[ℝ] X₀) (Q : Y →L[ℝ] Y₀) (h : J₀.comp P = Q.comp J) :
    ‖zeroTraceTimeGraphMap (μ := μ) J J₀ a P Q h‖ ≤ max ‖P‖ ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg P) (le_max_left _ _)) fun g => ?_
  have hP : ‖(P.compLpL 2 μ) g.val.1‖ ≤ ‖P‖*‖g.val.1‖ := by
    exact (P.compLpL 2 μ).le_of_opNorm_le P.norm_compLpL_le _
  have hQ : ‖(Q.compLpL 2 μ) g.val.2‖ ≤ ‖Q‖*‖g.val.2‖ := by
    exact (Q.compLpL 2 μ).le_of_opNorm_le Q.norm_compLpL_le _
  change max ‖(P.compLpL 2 μ) g.val.1‖ ‖(Q.compLpL 2 μ) g.val.2‖ ≤ max ‖P‖ ‖Q‖*‖g‖
  exact max_le (hP.trans (mul_le_mul (le_max_left _ _) (norm_fst_le g.val) (norm_nonneg _) (by positivity)))
    (hQ.trans (mul_le_mul (le_max_right _ _) (norm_snd_le g.val) (norm_nonneg _) (by positivity)))

omit [IsFiniteMeasure μ] [NullSingletonClass μ] in
/-- The forward complementary splitting costs at most the larger of the
two projection bounds in the supremum product norm. -/
theorem norm_complementarySectionEquiv_le
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (h₀ : ∀ x, P₀ (I₀ x) = x) (h₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) :
    ‖(complementarySectionEquiv P₀ I₀ P₁ I₁ h₀ h₁ hz₀ hz₁ hs).toContinuousLinearMap‖ ≤ max ‖P₀‖ ‖P₁‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg P₀) (le_max_left _ _)) fun x => ?_
  change max ‖P₀ x‖ ‖P₁ x‖ ≤ max ‖P₀‖ ‖P₁‖*‖x‖
  exact max_le ((P₀.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((P₁.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

omit [IsFiniteMeasure μ] [NullSingletonClass μ] in
/-- Reconstructing the full state costs at most the sum of the two
section bounds. -/
theorem norm_complementarySectionEquiv_symm_le
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (h₀ : ∀ x, P₀ (I₀ x) = x) (h₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) :
    ‖(complementarySectionEquiv P₀ I₀ P₁ I₁ h₀ h₁ hz₀ hz₁ hs).symm.toContinuousLinearMap‖ ≤ ‖I₀‖+‖I₁‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖I₀ x.1+I₁ x.2‖ ≤ (‖I₀‖+‖I₁‖)*‖x‖
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((I₀.le_opNorm x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _)))
    ((I₁.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))))

end DufetelleMath.Analysis
