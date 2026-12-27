/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion

/-! Uniformly bounded families with a common bounded observation. -/

open Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι : Type*} {E : ι → Type*} {F : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Each observation agrees with the observation at a fixed reference index. -/
noncomputable def uniformCommonObservations (A : ∀ i, E i →L[ℝ] F) (i₀ : ι) : Submodule ℝ (lp E ⊤) :=
  ⨅ i, ((A i).comp (lp.evalCLM ℝ E ⊤ i)-(A i₀).comp (lp.evalCLM ℝ E ⊤ i₀)).ker

theorem mem_uniformCommonObservations_iff (A : ∀ i, E i →L[ℝ] F) (i₀ : ι) (u : lp E ⊤) :
    u ∈ uniformCommonObservations A i₀ ↔ ∀ i, A i (u i) = A i₀ (u i₀) := by
  simp only [uniformCommonObservations,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    sub_apply,ContinuousLinearMap.comp_apply,sub_eq_zero]
  rfl

/-- Equality of bounded observations is a closed constraint. -/
theorem isClosed_uniformCommonObservations (A : ∀ i, E i →L[ℝ] F) (i₀ : ι) :
    IsClosed (uniformCommonObservations A i₀ : Set (lp E ⊤)) := by
  have he : (uniformCommonObservations A i₀ : Set (lp E ⊤)) = ⋂ i, {u | A i (u i) = A i₀ (u i₀)} := by
    ext u
    simp only [SetLike.mem_coe,mem_uniformCommonObservations_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq ((A i).continuous.comp (lp.evalCLM ℝ E ⊤ i).continuous)
    ((A i₀).continuous.comp (lp.evalCLM ℝ E ⊤ i₀).continuous)

/-- Uniformly bounded compatible observations form a complete space when the local states do. -/
theorem completeSpace_uniformCommonObservations [∀ i, CompleteSpace (E i)]
    (A : ∀ i, E i →L[ℝ] F) (i₀ : ι) : CompleteSpace (uniformCommonObservations A i₀) :=
  (isClosed_uniformCommonObservations A i₀).completeSpace_coe

/-- Assemble the states with the same bound as their common local budget. -/
theorem exists_uniformCommonObservations_of_bound (A : ∀ i, E i →L[ℝ] F) (i₀ : ι)
    (u : ∀ i, E i) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i, ‖u i‖ ≤ C) (he : ∀ i, A i (u i) = A i₀ (u i₀)) :
    ∃ U : uniformCommonObservations A i₀, ‖U‖ ≤ C ∧ ∀ i, U.val i = u i := by
  let v : lp E ⊤ := ⟨u,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hB i⟩⟩
  let U : uniformCommonObservations A i₀ := ⟨v,(mem_uniformCommonObservations_iff A i₀ v).mpr he⟩
  exact ⟨U,lp.norm_le_of_forall_le hC hB,fun _ => rfl⟩

end DufetelleMath.Analysis
