/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.NormNum

/-! Control of the state derivative of a residual with a quadratic zero-parameter slice. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E A X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At the reference parameter, the quadratic slice determines the partial derivative
in the state, even when the full parameter and the quadratic input spaces differ. -/
theorem quadraticSlice_bound (B : (A × X) →L[ℝ] (A × X) →L[ℝ] X)
    (F : E × X → X) (f x₀ : X)
    (hs : ∀ x, F (0,x) = x - (f + B (0,x) (0,x)))
    (hd : DifferentiableAt ℝ F (0,x₀)) (hb : ‖B‖*‖x₀‖ ≤ 1/8) :
    ‖ContinuousLinearMap.id ℝ X - fderiv ℝ F (0,x₀) ∘L ContinuousLinearMap.inr ℝ E X‖ ≤ 1/2 := by
  let J := ContinuousLinearMap.inr ℝ A X
  let z := J x₀
  let Q := B z + B.flip z
  have hQ : HasFDerivAt (fun w => B w w) Q z := by
    simpa only [ContinuousLinearMap.comp_id, id_eq] using B.hasFDerivAt.clm_apply (hasFDerivAt_id z)
  have he : (fun x => x - F (0,x)) = fun x => f + B (J x) (J x) := by
    funext x
    rw [hs, sub_sub_cancel]
    rfl
  have h₁ : HasFDerivAt (fun x => x - F (0,x))
      (ContinuousLinearMap.id ℝ X - fderiv ℝ F (0,x₀) ∘L ContinuousLinearMap.inr ℝ E X) x₀ :=
    (hasFDerivAt_id x₀).sub
      (hd.hasFDerivAt.comp x₀ (ContinuousLinearMap.inr ℝ E X).hasFDerivAt)
  have h₂ : HasFDerivAt (fun x => f + B (J x) (J x)) (Q.comp J) x₀ :=
    (hQ.comp x₀ J.hasFDerivAt).const_add f
  rw [he] at h₁
  have hz : ‖z‖ ≤ ‖x₀‖ :=
    max_le (norm_zero.le.trans (norm_nonneg _)) le_rfl
  have hB := (mul_le_mul_of_nonneg_left hz (norm_nonneg B)).trans hb
  have hbound : ‖Q‖ ≤ 1/2 := by
    have hu := (B.le_opNorm z).trans hB
    have hv : ‖B.flip z‖ ≤ 1/8 := (B.flip.le_opNorm z).trans (by rwa [B.opNorm_flip])
    exact (norm_add_le _ _).trans ((add_le_add hu hv).trans (by norm_num))
  rw [h₁.unique h₂]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg Q) (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans hbound

end DufetelleMath.Analysis
