/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerTimePath

/-! The contractive embedding of continuous compact-time paths in the bounded Bochner space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} (hT : 0 ≤ T)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T

omit [NormedSpace ℝ X] in
/-- The clamped extension to bounded Bochner classes is contractive. -/
theorem norm_boundedBochnerTimePath_le (f : C(Θ,X)) : ‖boundedBochnerTimePath hT f‖ ≤ ‖f‖ := by
  have hb : ∀ᵐ t ∂τ, ‖boundedBochnerTimePath hT f t‖ ≤ ‖f‖ := by
    filter_upwards [boundedBochnerTimePath_ae hT f] with t ht
    exact (congrArg norm ht).le.trans (ContinuousMap.norm_coe_le_norm f _)
  simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul] using
    Lp.norm_le_of_ae_bound (norm_nonneg f) hb

/-- The compact-time Bochner construction is a bounded linear map. -/
noncomputable def boundedBochnerTimePathCLM : C(Θ,X) →L[ℝ] Lp X ⊤ τ := by
  let E : C(Θ,X) →ₗ[ℝ] Lp X ⊤ τ := {
    toFun := boundedBochnerTimePath hT
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [boundedBochnerTimePath_ae hT (f+g),boundedBochnerTimePath_ae hT f,
        boundedBochnerTimePath_ae hT g,Lp.coeFn_add (boundedBochnerTimePath hT f) (boundedBochnerTimePath hT g)]
        with t hfg hf hg he
      exact hfg.trans ((congrArg₂ (·+·) hf.symm hg.symm).trans he.symm)
    map_smul' := by
      intro a f
      apply Lp.ext
      filter_upwards [boundedBochnerTimePath_ae hT (a • f),boundedBochnerTimePath_ae hT f,
        Lp.coeFn_smul a (boundedBochnerTimePath hT f)] with t haf hf he
      exact haf.trans ((congrArg (a • ·) hf.symm).trans he.symm) }
  exact E.mkContinuous 1 (fun f => (norm_boundedBochnerTimePath_le hT f).trans_eq (one_mul _).symm)

@[simp]
theorem boundedBochnerTimePathCLM_apply (f : C(Θ,X)) :
    boundedBochnerTimePathCLM hT f = boundedBochnerTimePath hT f := rfl

end DufetelleMath.Analysis
