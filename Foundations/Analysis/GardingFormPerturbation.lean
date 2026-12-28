/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-! Gårding coercivity under a bounded change of the spatial form. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A perturbation bounded in the form-domain operator norm costs the same
amount from the positive energy coefficient. -/
theorem garding_of_spatialForm_perturbation {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : V →L[ℝ] H) (A B : V →L[ℝ] V →L[ℝ] ℝ) {κ β δ : ℝ}
    (hA : ∀ u, κ*‖u‖^2 ≤ A u u+β*‖S u‖^2) (hB : ‖B-A‖ ≤ δ) :
    ∀ u, (κ-δ)*‖u‖^2 ≤ B u u+β*‖S u‖^2 := by
  intro u
  have he : ‖(B-A) u u‖ ≤ δ*‖u‖^2 := by
    calc
      _ ≤ ‖(B-A) u‖*‖u‖ := ((B-A) u).le_opNorm u
      _ ≤ (‖B-A‖*‖u‖)*‖u‖ :=
        mul_le_mul_of_nonneg_right ((B-A).le_opNorm u) (norm_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  rw [sub_apply,sub_apply,Real.norm_eq_abs] at he
  have h := (neg_le_neg he).trans (neg_abs_le (B u u-A u u))
  linarith only [h,hA u]

end DufetelleMath.Analysis
