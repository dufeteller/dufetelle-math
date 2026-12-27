/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Identity and composition of constant operators lifted to Bochner spaces. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y Z : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem compLpL_id : (ContinuousLinearMap.id ℝ X).compLpL p μ = ContinuousLinearMap.id ℝ (Lp X p μ) := by
  ext u : 1
  exact Lp.ext ((ContinuousLinearMap.id ℝ X).coeFn_compLpL u)

theorem compLpL_comp (A : Y →L[ℝ] Z) (B : X →L[ℝ] Y) :
    (A.comp B).compLpL p μ = (A.compLpL p μ).comp (B.compLpL p μ) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [(A.comp B).coeFn_compLpL u,A.coeFn_compLpL (B.compLpL p μ u),B.coeFn_compLpL u]
    with x hab ha hb
  change (A.comp B).compLpL p μ u x = A.compLpL p μ (B.compLpL p μ u) x
  rw [hab,ha,hb,ContinuousLinearMap.comp_apply]

end DufetelleMath.Analysis
