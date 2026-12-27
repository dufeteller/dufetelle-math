/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion

/-! Complete spaces of uniformly bounded compatible local states. -/

open Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Bounded families whose local states agree under the specified change
of coordinates. Each compatibility constraint is a closed linear equation. -/
noncomputable def uniformCompatibleFamily (A : ∀ i j, E i →L[ℝ] E j) : Submodule ℝ (lp E ⊤) :=
  ⨅ i, ⨅ j, ((A i j).comp (lp.evalCLM ℝ E ⊤ i)-lp.evalCLM ℝ E ⊤ j).ker

theorem mem_uniformCompatibleFamily_iff (A : ∀ i j, E i →L[ℝ] E j) (u : lp E ⊤) :
    u ∈ uniformCompatibleFamily A ↔ ∀ i j, A i j (u i) = u j := by
  simp only [uniformCompatibleFamily,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,sub_apply,
    ContinuousLinearMap.comp_apply,sub_eq_zero]
  all_goals rfl

theorem isClosed_uniformCompatibleFamily (A : ∀ i j, E i →L[ℝ] E j) :
    IsClosed (uniformCompatibleFamily A : Set (lp E ⊤)) := by
  have he : (uniformCompatibleFamily A : Set (lp E ⊤)) = ⋂ i, ⋂ j, {u | A i j (u i) = u j} := by
    ext u
    simp only [SetLike.mem_coe,mem_uniformCompatibleFamily_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact isClosed_eq ((A i j).continuous.comp (lp.evalCLM ℝ E ⊤ i).continuous)
    (lp.evalCLM ℝ E ⊤ j).continuous

/-- Completeness requires completeness of the local state spaces and
continuity of the change-of-coordinate maps. -/
theorem completeSpace_uniformCompatibleFamily [∀ i, CompleteSpace (E i)] (A : ∀ i j, E i →L[ℝ] E j) :
    CompleteSpace (uniformCompatibleFamily A) :=
  (isClosed_uniformCompatibleFamily A).completeSpace_coe

/-- A common local budget gives an element of the compatible space with
the same budget in its uniform norm. -/
theorem exists_uniformCompatibleFamily_of_bound (A : ∀ i j, E i →L[ℝ] E j) (u : ∀ i, E i)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i, ‖u i‖ ≤ C) (he : ∀ i j, A i j (u i) = u j) :
    ∃ U : uniformCompatibleFamily A, ‖U‖ ≤ C ∧ ∀ i, U.val i = u i := by
  let v : lp E ⊤ := ⟨u,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hB i⟩⟩
  let U : uniformCompatibleFamily A := ⟨v,(mem_uniformCompatibleFamily_iff A v).mpr he⟩
  exact ⟨U,lp.norm_le_of_forall_le hC hB,fun _ => rfl⟩

end DufetelleMath.Analysis
