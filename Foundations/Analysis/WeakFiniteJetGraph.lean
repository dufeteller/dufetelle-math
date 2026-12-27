/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion

/-! Closed finite weak jet graphs built from bounded test functionals. -/

open Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => fun n => lp (fun _ : Fin (n+1) => E) ⊤

/-- Order-zero through order-`n` states linked by bounded weak tests at
each successive pair of orders. -/
noncomputable def weakFiniteJetGraph (n : ℕ) (value derivTest : ι → E →L[ℝ] F) :
    Submodule ℝ (J n) :=
  ⨅ k : Fin n, ⨅ φ : ι,
    ((value φ).comp (lp.evalCLM ℝ (fun _ : Fin (n+1) => E) ⊤ k.succ)-(derivTest φ).comp (lp.evalCLM ℝ (fun _ : Fin (n+1) => E) ⊤ k.castSucc)).ker

theorem mem_weakFiniteJetGraph_iff (n : ℕ) (value derivTest : ι → E →L[ℝ] F) (u : J n) :
    u ∈ weakFiniteJetGraph n value derivTest ↔ ∀ (k : Fin n) (φ : ι),
      value φ (u k.succ) = derivTest φ (u k.castSucc) := by
  simp only [weakFiniteJetGraph,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    sub_apply,ContinuousLinearMap.comp_apply,sub_eq_zero]
  all_goals rfl

theorem isClosed_weakFiniteJetGraph (n : ℕ) (value derivTest : ι → E →L[ℝ] F) :
    IsClosed (weakFiniteJetGraph n value derivTest : Set (J n)) := by
  have he : (weakFiniteJetGraph n value derivTest : Set (J n)) =
      ⋂ (k : Fin n), ⋂ (φ : ι), {u | value φ (u k.succ) = derivTest φ (u k.castSucc)} := by
    ext u
    simp only [SetLike.mem_coe,mem_weakFiniteJetGraph_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  refine isClosed_iInter fun k => isClosed_iInter fun φ => ?_
  exact isClosed_eq ((value φ).continuous.comp (lp.evalCLM ℝ (fun _ : Fin (n+1) => E) ⊤ k.succ).continuous)
    ((derivTest φ).continuous.comp (lp.evalCLM ℝ (fun _ : Fin (n+1) => E) ⊤ k.castSucc).continuous)

/-- Completing the ambient state space preserves the weak derivative
identities at every finite order. -/
theorem completeSpace_weakFiniteJetGraph [CompleteSpace E] (n : ℕ) (value derivTest : ι → E →L[ℝ] F) :
    CompleteSpace (weakFiniteJetGraph n value derivTest) :=
  (isClosed_weakFiniteJetGraph n value derivTest).completeSpace_coe

/-- Assemble a finite weak jet with its common state budget. -/
theorem exists_weakFiniteJetGraph_of_bound (n : ℕ) (value derivTest : ι → E →L[ℝ] F)
    (u : Fin (n+1) → E) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ k, ‖u k‖ ≤ C)
    (he : ∀ (k : Fin n) (φ : ι), value φ (u k.succ) = derivTest φ (u k.castSucc)) :
    ∃ U : weakFiniteJetGraph n value derivTest, ‖U‖ ≤ C ∧ ∀ k, U.val k = u k := by
  let v : J n := ⟨u,memℓp_infty ⟨C,by rintro _ ⟨k,rfl⟩; exact hB k⟩⟩
  let U : weakFiniteJetGraph n value derivTest := ⟨v,(mem_weakFiniteJetGraph_iff n value derivTest v).mpr he⟩
  exact ⟨U,lp.norm_le_of_forall_le hC hB,fun _ => rfl⟩

end DufetelleMath.Analysis
