/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakMarketDomain

/-! Bounded linear lifting of additive market increments by a fixed reciprocal. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Z Ω W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {D : PointwiseBanachAlgebraData Z Ω}
  {m : W → Ω → ℝ} {a : Ω → ℝ} {C K : ℝ}

theorem HasCIRMarketEmbedding.relative (h : HasCIRMarketEmbedding D m C)
    (u : PointwiseBanachAlgebra D) (hu : ‖u‖ ≤ K)
    (he : ∀ t, PointwiseBanachAlgebra.evalAlgHom t u = (a t)⁻¹) :
    HasCIRMarketEmbedding D (fun w t => m w t / a t) (K*C) := by
  obtain ⟨L,hL,eL⟩ := h
  let F := ContinuousLinearMap.mul ℝ (PointwiseBanachAlgebra D) u
  have hf : ‖F‖ ≤ ‖u‖ := F.opNorm_le_bound (norm_nonneg _) (fun x => norm_mul_le u x)
  refine ⟨F.comp L,(ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hf.trans hu) hL (norm_nonneg _) ((norm_nonneg _).trans hu)),?_⟩
  intro w t
  change PointwiseBanachAlgebra.evalAlgHom t (u * L w) = m w t / a t
  rw [map_mul,he,eL,div_eq_inv_mul]

end DufetelleMath.MathematicalFinance
