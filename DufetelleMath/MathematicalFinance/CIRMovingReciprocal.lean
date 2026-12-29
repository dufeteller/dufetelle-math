/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketContinuity

/-! Supremum norm continuity of the reciprocal of a positive reference path. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {a₀ : ℝ} {a : Θ → ℝ → ℝ}
local notation "U" => BoundedContinuousFunction ℝ ℝ

private theorem invDistance {x y : ℝ} (h : 0 < a₀) (hx : a₀ ≤ x) (hy : a₀ ≤ y) :
    dist x⁻¹ y⁻¹ ≤ (a₀*a₀)⁻¹ * dist x y := by
  have hx' := h.trans_le hx
  have hy' := h.trans_le hy
  rw [Real.dist_eq,Real.dist_eq,show x⁻¹ - y⁻¹ = (y-x)/(x*y) by field_simp,
    abs_div,abs_of_pos (mul_pos hx' hy'),abs_sub_comm,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos h h) (mul_le_mul hx hy h.le hx'.le)

theorem exists_cirMovingContinuousReciprocal (A : C(Θ,U)) (ha : ∀ t x, A t x = a t x)
    (h : 0 < a₀) (he : ∀ t x, a₀ ≤ a t x) :
    ∃ B : C(Θ,U), ∀ t x, B t x = (a t x)⁻¹ := by
  let f (x : ℝ) := (max x a₀)⁻¹
  have hf : LipschitzWith ⟨(a₀*a₀)⁻¹,by positivity⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hl := (LipschitzWith.id.max_const a₀).dist_le_mul x y
    simp only [id_eq,NNReal.coe_one,one_mul] at hl
    exact (invDistance h (le_max_right x _) (le_max_right y _)).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))
  refine ⟨⟨fun t => BoundedContinuousFunction.comp f hf (A t),
    (BoundedContinuousFunction.continuous_comp hf).comp A.continuous⟩,fun t x => ?_⟩
  change (max (A t x) a₀)⁻¹ = _
  rw [ha,max_eq_left (he t x)]

end DufetelleMath.MathematicalFinance
