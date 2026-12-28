/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MarkedPivotAction
import Foundations.Analysis.AnalyticPriceDiscs

open scoped NNReal

/-! Terminal prices at fixed initial data and their adjoints. -/

open Metric
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Step" => ((D → H →L[ℝ] H) × (H →L[ℝ] H))

/-- The price is represented by the payoff on the final marked state.
With fixed initial data only the market component of the adjoint enters. -/
def IsFixedMarkedPriceAt (d : D) (steps : List Step) (e : H)
    (payoff : H →L[ℝ] ℝ) (f : D → ℝ) : Prop :=
  let adj := markedPropagationAdjoint d payoff steps e
  (∀ p, f p = payoff (markedLinearPropagation steps p e)) ∧
    AnalyticAt ℝ f d ∧ HasFDerivAt f adj.2 d ∧
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p ∈ ball d r,
      |f p - f d - adj.2 (p-d)| ≤ C * ‖p-d‖^2

theorem HasMarkedAdjointAt.fixed {d : D} {steps : List Step} {e : H}
    {payoff : H →L[ℝ] ℝ} {f : D → ℝ}
    (h : HasMarkedAdjointAt d steps (fun _ => e) payoff)
    (hf : ∀ p, f p = payoff (markedLinearPropagation steps p e)) :
    IsFixedMarkedPriceAt d steps e payoff f := by
  rw [funext hf]
  have hd := h.2.1
  rw [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add] at hd
  refine ⟨fun _ => rfl,h.1,hd,?_⟩
  obtain ⟨r,C,hr,hC,hb⟩ := h.2.2
  refine ⟨r,C,hr,hC,fun p hp => ?_⟩
  have hbd := hb p hp
  rw [hd.fderiv] at hbd
  exact hbd

/-- The market component of the pullback has a Cauchy remainder with
one radius and bound in all real directions, including the half-sphere. -/
theorem IsFixedMarkedPriceAt.cauchy {d : D} {steps : List Step} {e : H}
    {payoff : H →L[ℝ] ℝ} {f : D → ℝ} (h : IsFixedMarkedPriceAt d steps e payoff f) :
    let adj := markedPropagationAdjoint d payoff steps e
    ∃ r : ℝ≥0, ∃ P : ℝ, 0 < r ∧ 0 ≤ P ∧ HasAnalyticPriceDiscs f d r P ∧
      ∀ v : D, ‖v‖ ≤ (r : ℝ)/2 →
        |f (d+v) - f d - adj.2 v| ≤ 2*P*‖v‖^2/(r : ℝ)^2 := by
  obtain ⟨r,P,hr,hP,hd⟩ := exists_analyticPriceDiscs h.2.1
  refine ⟨r,P,hr,hP,hd,fun v hv => ?_⟩
  have hc := hd.remainder hr hP hv
  rw [h.2.2.1.fderiv] at hc
  exact hc

end DufetelleMath.Analysis
