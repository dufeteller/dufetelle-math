/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily

/-! Multiplying scalar and vector-valued Bochner fields in mixed norms. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def smulByScalar : ℝ →L[ℝ] X →L[ℝ] X :=
  ContinuousLinearMap.lsmul ℝ ℝ

/-- A bounded scalar field multiplies a vector-valued Bochner field. -/
noncomputable def bochnerScalarMul : Lp ℝ ⊤ μ →L[ℝ] Lp X p μ →L[ℝ] Lp X p μ :=
  (lpTopOperatorFamily μ p).comp ((smulByScalar (X := X)).compLpL ⊤ μ)

/-- A bounded vector-valued field multiplies an integrable scalar field. -/
noncomputable def bochnerVectorMul : Lp X ⊤ μ →L[ℝ] Lp ℝ p μ →L[ℝ] Lp X p μ :=
  (lpTopOperatorFamily μ p).comp ((smulByScalar (X := X)).flip.compLpL ⊤ μ)

theorem bochnerScalarMul_ae (b : Lp ℝ ⊤ μ) (u : Lp X p μ) :
    bochnerScalarMul b u =ᵐ[μ] fun x => b x • u x := by
  let M := smulByScalar (X := X)
  filter_upwards [lpTopOperatorFamily_ae (M.compLpL ⊤ μ b) u,M.coeFn_compLpL b] with x hM hB
  change lpTopOperatorFamily μ p (M.compLpL ⊤ μ b) u x = _
  rw [hM,hB]
  rfl

theorem bochnerVectorMul_ae (u : Lp X ⊤ μ) (b : Lp ℝ p μ) :
    bochnerVectorMul u b =ᵐ[μ] fun x => b x • u x := by
  let M := (smulByScalar (X := X)).flip
  filter_upwards [lpTopOperatorFamily_ae (M.compLpL ⊤ μ u) b,M.coeFn_compLpL u] with x hM hB
  change lpTopOperatorFamily μ p (M.compLpL ⊤ μ u) b x = _
  rw [hM,hB]
  rfl

/-- The product is bounded by the supremum of the scalar multiplier. -/
theorem norm_bochnerScalarMul_le (b : Lp ℝ ⊤ μ) (u : Lp X p μ) :
    ‖bochnerScalarMul b u‖ ≤ ‖b‖*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bochnerScalarMul_ae b u,ae_norm_le_boundedBochnerClass b] with x he hx
  change ‖bochnerScalarMul b u x‖ ≤ _
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The product is bounded by the supremum of the vector-valued multiplier. -/
theorem norm_bochnerVectorMul_le (u : Lp X ⊤ μ) (b : Lp ℝ p μ) :
    ‖bochnerVectorMul u b‖ ≤ ‖u‖*‖b‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bochnerVectorMul_ae u b,ae_norm_le_boundedBochnerClass u] with x he hx
  change ‖bochnerVectorMul u b x‖ ≤ _
  rw [he,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end DufetelleMath.Analysis
