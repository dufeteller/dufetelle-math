/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardIncrements

/-! A common solution for local uniqueness and all subsequent pricing statements. -/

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

/-- Both assertions select the same state on their common domain. -/
def HasCommonMarketState {W X : Type} (Good : W → X → Prop)
    (Base Result : (W → X → Prop) → Prop) : Prop :=
  ∃ u : W → X, Base (fun w x => Good w x ∧ x = u w) ∧ Result (fun w x => Good w x ∧ x = u w)

theorem HasCommonMarketState.transfer {W X : Type} {Good : W → X → Prop}
    {Base F G : (W → X → Prop) → Prop}
    (lift : ∀ P : W → X → Prop, (∀ h x, P h x → Good h x) → F P → G P)
    (h : HasCommonMarketState Good Base F) :
    HasCommonMarketState Good Base G :=
  h.elim fun u hu => ⟨u,hu.1,lift _ (fun _ _ hx => hx.1) hu.2⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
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

/-- The state properties retained on the entire market ball. -/
def IsCIRForwardMarketState (hs : 2 ≤ n+1) (R : Eqn) (stationary : Bool) (tol : ℝ)
    (p : ℝ → ℝ → ℝ) (ξ : ℝ) (h : Mark) (x : X) : Prop :=
  ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
    IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
    HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
    IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
      (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst)

/-- The fixed point is unique in the state ball. Its value at every perturbation
in the closed market ball is also prescribed in the property passed to the pricing theorem. -/
def HasCIRLinkedState (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ) (stationary : Bool)
    (r d ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (Result : (Mark → X → Prop) → Prop) : Prop :=
  HasCommonMarketState (IsCIRForwardMarketState hν hr hT n a q c hs R stationary tol p ξ)
    (HasCIRPhysicalMarketBranchWith hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C)
      R H stationary r d ε) Result

theorem HasCIRLinkedState.transfer (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ)
    (stationary : Bool) (r d ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ)
    {F G : (Mark → X → Prop) → Prop}
    (lift : ∀ Good : Mark → X → Prop, (∀ h x, Good h x →
      IsCIRForwardMarketState hν hr hT n a q c hs R stationary tol p ξ h x) → F Good → G Good)
    (h : HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε tol p ξ F) :
    HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε tol p ξ G := by
  have move := @HasCommonMarketState.transfer Mark X
    (IsCIRForwardMarketState hν hr hT n a q c hs R stationary tol p ξ)
    (HasCIRPhysicalMarketBranchWith hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C)
      R H stationary r d ε) F G
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `move)
      (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `h)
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

end DufetelleMath.MathematicalFinance
