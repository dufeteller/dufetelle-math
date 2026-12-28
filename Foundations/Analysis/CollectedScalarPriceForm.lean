/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceForm

/-! Combining the scored scalar current with the scalar reaction. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "B" => (Lp ℝ ⊤ μ : Type _)

/-- The scored flux acts against the derivative of the weighted test, while
its score and the reaction can be collected into two bounded coefficients. -/
theorem weightedScalarPriceForm_eq_scoredCurrent (S D : V →L[ℝ] H) (a b L q : B) (u v : V) :
    weightedScalarPriceForm S D a b (bochnerScalarMul L a) (bochnerScalarMul L b+q) u v =
      inner ℝ (bochnerScalarMul a (D u)+bochnerScalarMul b (S u)) (D v+bochnerScalarMul L (S v)) +
      ∫ x, q x*S u x*S v x ∂μ := by
  have hmove (c : B) (v₁ v₂ : H) :
      inner ℝ (bochnerScalarMul (bochnerScalarMul L c) v₁) v₂ =
        inner ℝ (bochnerScalarMul c v₁) (bochnerScalarMul L v₂) := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bochnerScalarMul_ae (bochnerScalarMul L c) v₁,bochnerScalarMul_ae L c,
      bochnerScalarMul_ae c v₁,bochnerScalarMul_ae L v₂] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    simp only [smul_eq_mul,Real.inner_apply]
    ring
  have hq : inner ℝ (bochnerScalarMul q (S u)) (S v) = ∫ x, q x*S u x*S v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bochnerScalarMul_ae q (S u)] with x hx
    rw [hx]
    simp only [smul_eq_mul,Real.inner_apply]
  rw [weightedScalarPriceForm_apply,map_add,add_apply,
    inner_add_left,hmove,hmove,hq,inner_add_right,inner_add_left,inner_add_left]
  abel

end DufetelleMath.Analysis
