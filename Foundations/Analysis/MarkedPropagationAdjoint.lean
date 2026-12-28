/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MarkedPropagationRemainder
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Backward adjoint of a finite sequence of propagations and fixed marks. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Step" => ((D → E →L[ℝ] E) × (E →L[ℝ] E))
local notation "Adj" => ((E →L[ℝ] ℝ) × (D →L[ℝ] ℝ))

/-- The first component pulls the payoff back to the initial state.
The second accumulates the market sensitivities at the intermediate states. -/
noncomputable def markedPropagationAdjoint (d : D) (payoff : E →L[ℝ] ℝ) :
    List Step → E → Adj
  | [], _ => (payoff,0)
  | (A,M) :: rest, x =>
    let tail := markedPropagationAdjoint d payoff rest (M (A d x))
    let v := tail.1.comp M
    (v.comp (A d), v.comp ((fderiv ℝ A d).flip x) + tail.2)

/-- The pullback evaluates the unperturbed payoff, even when the marks
are signed and have no pointwise regularity. -/
theorem markedPropagationAdjoint_value (d : D) (payoff : E →L[ℝ] ℝ)
    (steps : List Step) (x v : E) :
    (markedPropagationAdjoint d payoff steps x).1 v =
      payoff (markedLinearPropagation steps d v) := by
  induction steps generalizing x v with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨A,M⟩
    exact ih (M (A d x)) (M (A d v))

/-- Differentiate each interval once and transport the resulting
directional load by the backward payoff functional. -/
theorem hasFDerivAt_markedPropagationAdjoint (d : D) (payoff : E →L[ℝ] ℝ)
    (steps : List Step) (h : ∀ step ∈ steps, DifferentiableAt ℝ step.1 d)
    {x : D → E} {dx : D →L[ℝ] E} (hx : HasFDerivAt x dx d) :
    let adj := markedPropagationAdjoint d payoff steps (x d)
    HasFDerivAt (fun p => payoff (markedLinearPropagation steps p (x p)))
      (adj.1.comp dx + adj.2) d := by
  induction steps generalizing x dx with
  | nil =>
    change HasFDerivAt (fun p => payoff (x p)) (payoff.comp dx + 0) d
    rw [add_zero]
    exact payoff.hasFDerivAt.comp d hx
  | cons step rest ih =>
    rcases step with ⟨A,M⟩
    have ha : DifferentiableAt ℝ A d := h _ (List.mem_cons_self ..)
    let y := fun p => M (A p (x p))
    let dy := M.comp ((A d).comp dx + (fderiv ℝ A d).flip (x d))
    have hy : HasFDerivAt y dy d := M.hasFDerivAt.comp d (ha.hasFDerivAt.clm_apply hx)
    have hh := ih (fun a hm => h a (List.mem_cons_of_mem _ hm)) hy
    let a := markedPropagationAdjoint d payoff rest (y d)
    have he : a.1.comp dy + a.2 =
        ((a.1.comp M).comp (A d)).comp dx +
          ((a.1.comp M).comp ((fderiv ℝ A d).flip (x d)) + a.2) := by
      ext v
      change a.1 (M (A d (dx v) + fderiv ℝ A d v (x d))) + a.2 v =
        a.1 (M (A d (dx v))) + (a.1 (M (fderiv ℝ A d v (x d))) + a.2 v)
      rw [map_add M,map_add,add_assoc]
    exact (congrArg (fun L => HasFDerivAt (fun p => payoff
      (markedLinearPropagation rest p (y p))) L d) he).mp hh

end DufetelleMath.Analysis
