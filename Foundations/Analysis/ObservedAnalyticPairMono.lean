import Foundations.Analysis.ObservedAnalyticPair

/-! Transferring a property of the two projections to a stronger realized state condition. -/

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

/-- A stronger state condition may be established after restricting the
coefficient neighborhood. Neither of the observation functions changes. -/
theorem HasObservedAnalyticPair.mono [hx : letI := σ.1; CompleteSpace X]
    [hz : letI := δ.1; CompleteSpace Z] {P Q : Conditions} {H : Property}
    (hp : HasObservedAnalyticPair σ δ P H)
    (h : ∀ᶠ u in 𝓝 (0 : F), ∀ w x a b, P w u x a b → Q w u x a b) :
    HasObservedAnalyticPair σ δ Q H := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨f,hf,hobs⟩ := hp
  have he : Tendsto (fun w : W × F => w.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  exact ⟨f,hf.mono ((he.eventually h).mono fun w hw z => hw w.1 z.1 z.2.1 z.2.2),hobs⟩

end DufetelleMath.Analysis
