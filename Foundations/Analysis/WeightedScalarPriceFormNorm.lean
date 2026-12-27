/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceForm

/-! A coefficient budget for the weighted scalar price form. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "B" => (Lp ℝ ⊤ μ : Type _)

/-- The weighted scalar form costs at most the sum of its coefficient
norms when both graph observations are contractions. -/
theorem norm_weightedScalarPriceForm_le (S D : V →L[ℝ] H) (a b c q : B)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) (hD : ∀ u, ‖D u‖ ≤ ‖u‖) :
    ‖weightedScalarPriceForm S D a b c q‖ ≤ ‖a‖+‖b‖+‖c‖+‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hPair (b : B) {x y : H} (hx : ‖x‖ ≤ ‖u‖) (hy : ‖y‖ ≤ ‖v‖) :
      ‖inner ℝ (bochnerScalarMul b x) y‖ ≤ ‖b‖*‖u‖*‖v‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) (bochnerScalarMul b x) y).trans
      (mul_le_mul ((norm_bochnerScalarMul_le b x).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) hy (norm_nonneg _) (by positivity))
  rw [weightedScalarPriceForm_apply]
  calc
    _ ≤ ‖inner ℝ (bochnerScalarMul a (D u)) (D v)‖ + ‖inner ℝ (bochnerScalarMul b (S u)) (D v)‖ +
        (‖inner ℝ (bochnerScalarMul c (D u)) (S v)‖+‖inner ℝ (bochnerScalarMul q (S u)) (S v)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ‖a‖*‖u‖*‖v‖+‖b‖*‖u‖*‖v‖+(‖c‖*‖u‖*‖v‖+‖q‖*‖u‖*‖v‖) :=
      add_le_add (add_le_add (hPair a (hD u) (hD v)) (hPair b (hS u) (hD v)))
        (add_le_add (hPair c (hD u) (hS v)) (hPair q (hS u) (hS v)))
    _ = _ := by ring

end DufetelleMath.Analysis
