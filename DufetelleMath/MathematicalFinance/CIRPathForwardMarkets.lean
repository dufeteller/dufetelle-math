/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPathJetTransfer
import DufetelleMath.MathematicalFinance.CIRPricedForwardMarkets

/-! Continuous path prices on the full perturbed forward branch. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

open DufetelleMath.Analysis

section General

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- The state, both forward equations and all prices on the continuous
realization are obtained on the same initial intervals, with a common state radius. -/
def HasCIRPathForwardMarkets (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ) (ρ b : I → ℝ → ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPathJetBranch hν hr ht n hs a ξ q c
      (b ∘ initialIntervalTimeInclusion t.prop.2) p (fun h u x w y =>
      (((((((IsCIRStateRadius hν hr ht n R x ∧
        IsCIRSignedPerturbedState hν hr ht n hs a ξ q c (P t) stationary R h u x w y) ∧
        @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ IsCIRNonnegativeState hν hr ht n x) ∧
        IsCIRProbabilityState hν hr ht n p x) ∧
          HasCIRMarkedProjection hν hr ht n hs a p h u.2.1 x w y) ∧
      HasCIRPerturbedGenerator hν hr ht n hs a ξ (c 0) p u x w y ∧
      HasCIRPerturbedRates ht ν rate a ξ n hs (c 0)
        (fun s => ρ (initialIntervalTimeInclusion t.prop.2 s)) u w y) ∧
      IsCIRPerturbedStateForward hν hr ht n a c hs ξ p u x w y) ∧
      IsCIRPerturbedStateMarginal hν hr ht n a p h x)

theorem HasCIRPricedForwardMarkets.paths (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ)
    (ρ b : I → ℝ → ℝ)
    (href : ∀ t : I, 0 < t.val → HasCIRPricingReference ν rate p
      (fun z : I => q 0 z.val) (fun z => c 0 z.val) b (initialIntervalTimeInclusion t.prop.2))
    {l : ℕ} {C₀ : ℝ} (hc : ∀ σ : Measure ℝ, IsCIRBoundedPriceJet σ c (l+2) C₀)
    (sol : HasCIRPricedForwardMarkets hν hr n hs a ξ q c P stationary τ r δ p ρ b) :
    HasCIRPathForwardMarkets hν hr n hs a ξ q c P stationary τ r δ p ρ b := by
  let R := sol.2.choose
  have br := sol.2.choose_spec.2
  refine ⟨sol.1,R,sol.2.choose_spec.1,?_⟩
  intro t ht hτ
  have br₀ := br t ht hτ
  have ref := (href t ht).reindex
  have lift := cirPathJetTransfer hν hr ht n hs a ξ q c (b ∘ initialIntervalTimeInclusion t.prop.2) p
  -- Apply the transfer to the unchanged state predicate of the forward market.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let ty ← Lean.instantiateMVars (← Lean.Meta.inferType (← Lean.Meta.getFVarFromUserName `br₀))
    let ty := ty.headBeta.consumeMData.headBeta
    let some rel := ty.consumeMData.getAppArgs.back? | throwError "Expected a jet branch, got {ty}"
    let vars ← #[`ref,`l,`C₀,`hc,`br₀].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) (#[rel] ++ vars)
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The conclusion does not have the requested type"
    return proof

end General

end DufetelleMath.MathematicalFinance
