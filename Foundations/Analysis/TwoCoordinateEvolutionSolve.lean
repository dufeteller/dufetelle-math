/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TriangularEvolutionOfSplits

/-! Combining the two diagonal inverses of a split variational equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X Y X₀ X₁ Y₀ Y₁ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

/-- The coupling is the second load coordinate of the operator applied
to the section of the first state coordinate. -/
noncomputable def splitEvolutionCoupling (U : X ≃L[ℝ] X₀ × X₁) (F : Y ≃L[ℝ] Y₀ × Y₁)
    (A : X →L[ℝ] Y) : X₀ →L[ℝ] Y₁ :=
  ((ContinuousLinearMap.snd ℝ Y₀ Y₁).comp F.toContinuousLinearMap).comp
    (A.comp (U.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X₀ X₁)))

/-- The projected equation needs only the first coordinate, and the
restriction to the second coordinate is the other diagonal equation. -/
theorem exists_splitEvolutionEquiv (U : X ≃L[ℝ] X₀ × X₁) (F : Y ≃L[ℝ] Y₀ × Y₁)
    (A : X →L[ℝ] Y) (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁)
    (hB : ∀ x, (F (A x)).1 = B (U x).1)
    (hD : ∀ x, (F (A (U.symm (0,x)))).2 = D x) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ ‖U.symm.toContinuousLinearMap‖*
        max ‖B.symm.toContinuousLinearMap‖
          (‖D.symm.toContinuousLinearMap‖*(1+‖splitEvolutionCoupling U F A‖*‖B.symm.toContinuousLinearMap‖))*
        ‖F.toContinuousLinearMap‖ := by
  let C := splitEvolutionCoupling U F A
  let E := triangularEvolutionEquivOfSplits U F B D C
  refine ⟨E,?_,?_⟩
  · apply triangularEvolutionEquivOfSplits_eq
    intro x
    refine Prod.ext (hB x) ?_
    let L := ((ContinuousLinearMap.snd ℝ Y₀ Y₁).comp F.toContinuousLinearMap).comp
      (A.comp U.symm.toContinuousLinearMap)
    change (F (A x)).2 = L ((U x).1,0)+D (U x).2
    have he : x = U.symm ((U x).1,0)+U.symm (0,(U x).2) := by
      rw [← map_add,Prod.mk_add_mk,add_zero,zero_add,Prod.eta,U.symm_apply_apply]
    have h := congrArg (fun z : X => (F (A z)).2) he
    exact h.trans (by simp only [map_add,Prod.fst_add,Prod.snd_add,hD]; rfl)
  · exact norm_triangularEvolutionEquivOfSplits_symm_le U F B D C
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl le_rfl

end DufetelleMath.Analysis
