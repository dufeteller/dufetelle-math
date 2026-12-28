/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.Basic

/-! Passing a lower bound of a bijective operator to the inverse norm. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A pointwise bound on a continuous linear isomorphism bounds the
operator norm of its inverse by the same budget. -/
theorem exists_equiv_inverse_norm_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (hA : A.IsInvertible) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ u, ‖u‖ ≤ K*‖A u‖) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧ ‖E.symm.toContinuousLinearMap‖ ≤ K := by
  obtain ⟨E,hEq⟩ := hA
  refine ⟨E,hEq,ContinuousLinearMap.opNorm_le_bound _ hK fun y => ?_⟩
  have he : A (E.symm y) = y := (DFunLike.congr_fun hEq.symm _).trans (E.apply_symm_apply y)
  exact (hBound (E.symm y)).trans_eq (congrArg (fun z : Y => K*‖z‖) he)

end DufetelleMath.Analysis
