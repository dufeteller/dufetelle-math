/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardMarkedBranch
import DufetelleMath.MathematicalFinance.CIRPhysicalPricingBranch

/-! Positive pricing operators for the two calibrated physical laws. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "Mark" => CIRWeakMarket T (n+1)

local notation "Pure" => cirPairedPureSourceBudget hν hr n A
local notation "ProdBound" => cirPairedPhysicalSourceBudget ν rate n A
local notation "B₀" => cirConstantCoefficientJet A

local notation "I" => Icc (0 : ℝ) T₀
local notation "j₀" => ((0 : ℤ) : ℝ)

/-- The physical state, both forward laws, and all transitions are
on a single analytic branch with the same identified increments. -/
def HasCIRForwardPricingBranch (hs : 2 ≤ n+1) (R : Eqn) (stationary : Bool)
    (ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) (incl : Θ → I) : Prop :=
  HasCIRPhysicalPricingBranch hν hr hT n hs ε tol
    (fun h x => ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst))
    a ξ p (fun t => q 0 t.val) (fun t => c 0 t.val) r incl

theorem HasCIRForwardMarkedBranch.pricing (hs : 2 ≤ n+1) (R : Eqn) (stationary : Bool)
    (ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) (incl : Θ → I)
    (href : HasCIRPricingReference ν rate p (fun t : I => q 0 t.val) (fun t => c 0 t.val) r incl)
    (hb : HasCIRForwardMarkedBranch hν hr hT n a q c hs R stationary ε tol p ξ r incl) :
    HasCIRForwardPricingBranch hν hr hT n a q c hs R stationary ε tol p ξ r incl := by
  let Good : Mark → X → Prop :=
    (fun h x => ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst))
  have lift := @HasCIRPhysicalMarkedBranch.pricing ν rate T T₀ hν hr hT ι₀ ι₁ n hs ε tol Good a ξ p
    (fun t : I => q 0 t.val) (fun t => c 0 t.val) r incl
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `href)
      (← Lean.Meta.getFVarFromUserName `hb)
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

local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)

/-- One market radius for all horizons up to the admissible duration. -/
def HasCIRInitialPricingBranches (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRForwardPricingBranch hν hr ht n a q c hs (P t) stationary ε tol p ξ r
      (initialIntervalTimeInclusion t.property.2)

theorem HasCIRInitialMarkedBranches.pricing (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ)
    (href : ∀ t : I, 0 < t.val → HasCIRPricingReference ν rate p
      (fun z : I => q 0 z.val) (fun z => c 0 z.val) r (initialIntervalTimeInclusion t.property.2))
    (h : HasCIRInitialMarkedBranches hν hr n a q c hs P stationary τ tol p ξ r) :
    HasCIRInitialPricingBranches hν hr n a q c hs P stationary τ tol p ξ r := by
  refine h.elim fun ε hε => ⟨ε,hε.1,?_⟩
  intro t ht hτ
  exact HasCIRForwardMarkedBranch.pricing hν hr ht n a q c hs (P t) stationary ε tol p ξ r
    (initialIntervalTimeInclusion t.property.2) (href t ht) (hε.2 t ht hτ)

end DufetelleMath.MathematicalFinance
