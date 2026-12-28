/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProjectedAnalyticPair

/-! Attach a property of the observed functions to the same analytic state. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {W F X Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (δ : Σ M : NormedAddCommGroup Z, @NormedSpace ℝ Z _ M.toSeminormedAddCommGroup)
local notation "D" => (W × F)
local notation "State" => (X × Z × Z)
local notation "Conditions" => (W → F → X → Z → Z → Prop)
local notation "Property" => ((D → Z) → (D → Z) → Prop)

/-- The observed functions are the two coordinates of the realization.
This keeps the state and its Taylor estimates attached to the property. -/
def HasObservedAnalyticPair (P : Conditions) (H : Property) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ f : D → State,
    IsAnalyticRealization (fun w z => P w.1 w.2 z.1 z.2.1 z.2.2) f ∧
    H (fun w => (f w).2.1) (fun w => (f w).2.2)

theorem hasObservedAnalyticPair {P : Conditions} {H : Property} (r : ℝ) :
    letI := σ.1
    letI := σ.2
    letI := δ.1
    letI := δ.2
    (∃ f : D → State, IsAnalyticRealization (fun w z => P w.1 w.2 z.1 z.2.1 z.2.2) f) →
    (∀ w u x a b, P w u x a b → max ‖a‖ ‖b‖ ≤ r) →
    (∀ a b : D → Z, (∀ᶠ y in 𝓝 0, AnalyticAt ℝ a y ∧ AnalyticAt ℝ b y ∧
      max ‖a y‖ ‖b y‖ ≤ r) → H a b) → HasObservedAnalyticPair σ δ P H := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  rintro ⟨f,hf⟩ hb h
  have hp := hf.projectedPair (r := r) fun w z => hb w.1 w.2 z.1 z.2.1 z.2.2
  exact ⟨f,hf,h _ _ hp⟩

end DufetelleMath.Analysis
