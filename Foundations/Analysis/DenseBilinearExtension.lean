/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-! Extending a bounded bilinear product and its multiplicative observations by density. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous bilinear product on a dense linear isometric subspace extends
to the complete ambient space. -/
theorem exists_denseBilinearExtension [CompleteSpace E] (L : D →ₗᵢ[ℝ] E)
    (hL : DenseRange L) (M : D →L[ℝ] D →L[ℝ] D) :
    ∃ F : E →L[ℝ] E →L[ℝ] E, ∀ x y, F (L x) (L y) = L (M x y) := by
  let e := L.toContinuousLinearMap
  have hd : DenseRange e := hL
  have hu : IsUniformInducing e := L.isometry.isUniformInducing
  let A : D →L[ℝ] D →L[ℝ] E := (ContinuousLinearMap.compL ℝ D D E e).comp M
  let B : D →L[ℝ] E →L[ℝ] E := (A.extend e).flip
  refine ⟨(B.extend e).flip, ?_⟩
  intro x y
  change B.extend e (e y) (e x) = _
  rw [B.extend_eq hd hu]
  change A.extend e (e x) y = _
  rw [A.extend_eq hd hu]
  rfl

/-- Continuity propagates a multiplicative observation of the original product
to every pair in the ambient space. -/
theorem denseBilinearExtension_observation (L : D →ₗᵢ[ℝ] E) (hL : DenseRange L)
    (M : D →L[ℝ] D →L[ℝ] D) (F : E →L[ℝ] E →L[ℝ] E)
    (hF : ∀ x y, F (L x) (L y) = L (M x y)) (P : E →L[ℝ] ℝ)
    (hP : ∀ x y, P (L (M x y)) = P (L x) * P (L y)) :
    ∀ x y, P (F x y) = P x * P y := by
  refine hL.induction_on₂ ?_ ?_
  · exact isClosed_eq (P.continuous.comp F.continuous₂)
      ((P.continuous.comp continuous_fst).mul (P.continuous.comp continuous_snd))
  · intro x y
    rw [hF, hP]

end DufetelleMath.Analysis
