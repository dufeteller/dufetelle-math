/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Continuous linear changes of coordinates on Bochner spaces. -/

open MeasureTheory
open scoped ENNReal

namespace DufetelleMath.Analysis

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded linear isomorphism of values induces a bounded linear
isomorphism of their Bochner spaces by pointwise composition. -/
noncomputable def bochnerContinuousLinearEquiv (e : E ≃L[ℝ] F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) : Lp E p μ ≃L[ℝ] Lp F p μ := by
  let L := e.toContinuousLinearMap.compLpL p μ
  let R := e.symm.toContinuousLinearMap.compLpL p μ
  have hL (u : Lp E p μ) : R (L u) = u := by
    apply Lp.ext
    filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLpL (L u),
      e.toContinuousLinearMap.coeFn_compLpL u] with t ht ht'
    change (R (L u)) t = e.symm ((L u) t) at ht
    change (L u) t = e (u t) at ht'
    rw [ht, ht', e.symm_apply_apply]
  have hR (u : Lp F p μ) : L (R u) = u := by
    apply Lp.ext
    filter_upwards [e.toContinuousLinearMap.coeFn_compLpL (R u),
      e.symm.toContinuousLinearMap.coeFn_compLpL u] with t ht ht'
    change (L (R u)) t = e ((R u) t) at ht
    change (R u) t = e.symm (u t) at ht'
    rw [ht, ht', e.apply_symm_apply]
  exact ContinuousLinearEquiv.equivOfInverse L R hL hR

theorem norm_bochnerContinuousLinearEquiv_le (e : E ≃L[ℝ] F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    ‖(bochnerContinuousLinearEquiv e p μ).toContinuousLinearMap‖ ≤
      ‖e.toContinuousLinearMap‖ :=
  e.toContinuousLinearMap.norm_compLpL_le

theorem norm_bochnerContinuousLinearEquiv_symm_le (e : E ≃L[ℝ] F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    ‖(bochnerContinuousLinearEquiv e p μ).symm.toContinuousLinearMap‖ ≤
      ‖e.symm.toContinuousLinearMap‖ :=
  e.symm.toContinuousLinearMap.norm_compLpL_le

end DufetelleMath.Analysis
