/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily

/-! Lift bounded bilinear operations with one bounded Bochner input. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y Z : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Apply a spatial bilinear map pointwise with one bounded Bochner
input and one integrable Bochner input. -/
noncomputable def bochnerBilinearMixed (M : X →L[ℝ] Y →L[ℝ] Z) :
    Lp X ⊤ μ →L[ℝ] Lp Y p μ →L[ℝ] Lp Z p μ :=
  (lpTopOperatorFamily μ p).comp (M.compLpL ⊤ μ)

/-- The lifted mixed operation is represented by the underlying spatial
operation at almost every time. -/
theorem bochnerBilinearMixed_ae (M : X →L[ℝ] Y →L[ℝ] Z) (u : Lp X ⊤ μ) (v : Lp Y p μ) :
    bochnerBilinearMixed M u v =ᵐ[μ] fun t => M (u t) (v t) := by
  filter_upwards [lpTopOperatorFamily_ae (M.compLpL ⊤ μ u) v,M.coeFn_compLpL u] with t hs hu
  change lpTopOperatorFamily μ p (M.compLpL ⊤ μ u) v t = _
  rw [hs,hu]

/-- A pointwise product estimate lifts to the same constant in Bochner
norm, with the bounded input measured by its essential supremum. -/
theorem norm_bochnerBilinearMixed_le (M : X →L[ℝ] Y →L[ℝ] Z) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ x y, ‖M x y‖ ≤ C*‖x‖*‖y‖) (u : Lp X ⊤ μ) (v : Lp Y p μ) :
    ‖bochnerBilinearMixed M u v‖ ≤ C*‖u‖*‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bochnerBilinearMixed_ae M u v,ae_norm_le_boundedBochnerClass u] with t he hu
  change ‖bochnerBilinearMixed M u v t‖ ≤ _
  rw [he]
  exact (hM (u t) (v t)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hC) (norm_nonneg _))

end DufetelleMath.Analysis
