/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.KernelPenalty

/-! Uniform bounds for compensation and kernel penalties. -/

open InnerProductSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_add_hilbertPivotMass_le (A : V →L[ℝ] V →L[ℝ] ℝ) (P : V →L[ℝ] W)
    {K R c : ℝ} (ha : ‖A‖ ≤ K) (hp : ‖P‖ ≤ R) (hc : 0 ≤ c) :
    ‖A + c • hilbertPivotMass P‖ ≤ K + c*R^2 := by
  refine (norm_add_le A _).trans (add_le_add ha ?_)
  refine (ContinuousLinearMap.opNorm_smul_le c (hilbertPivotMass P)).trans ?_
  rw [Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ((norm_hilbertPivotMass_le_sq P).trans
    (pow_le_pow_left₀ (norm_nonneg _) hp 2)) hc

theorem add_hilbertPivotMass_apply_of_kernel (A : V →L[ℝ] V →L[ℝ] ℝ)
    (P : V →L[ℝ] W) (c : ℝ) {u : V} (hu : P u = 0) :
    (A + c • hilbertPivotMass P) u = A u := by
  ext v
  rw [add_apply,smul_apply,add_apply,smul_apply,hilbertPivotMass_apply,hu,inner_zero_left,
    smul_zero,add_zero]

end DufetelleMath.Analysis
