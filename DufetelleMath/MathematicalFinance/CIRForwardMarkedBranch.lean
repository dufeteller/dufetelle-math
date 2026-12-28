/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMarkedBranch
import DufetelleMath.MathematicalFinance.CIRInitialIncrements

/-! Marked variational adjoints for the same physical forward states. -/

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

/-- The physical state, both forward laws, and all band adjoints are
on a single analytic branch with the same identified increments. -/
def HasCIRForwardMarkedBranch (hs : 2 ≤ n+1) (R : Eqn) (stationary : Bool)
    (ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) (incl : Θ → I) : Prop :=
  HasCIRPhysicalMarkedBranch hν hr hT n hs ε tol
    (fun h x => ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst))
    a ξ (fun t => q 0 t.val) (fun t => c 0 t.val) r incl

theorem HasCIRForwardIncrements.marked (hs : 2 ≤ n+1) (R : Eqn) (stationary : Bool)
    (ε : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) (incl : Θ → I)
    {η Q C N k β : ℝ} (hi : Measurable incl) (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a (fun t : I => q 0 t.val) (fun t => c 0 t.val) r Q C N k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a Q C k η)
    (hb : HasCIRForwardIncrements hν hr hT n a q c hs R stationary ε (cirIncrementJetTolerance η) p ξ) :
    HasCIRForwardMarkedBranch hν hr hT n a q c hs R stationary ε
      (cirIncrementJetTolerance η) p ξ r incl := by
  let tol := cirIncrementJetTolerance η
  let Good : Mark → X → Prop :=
    (fun h x => ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst))
  have lift := @HasCIRPhysicalIncrementBranch.marked ν rate T T₀ hν hr hT ι₀ ι₁ n hs ε Good a ξ
    (fun t : I => q 0 t.val) (fun t => c 0 t.val) r incl η Q C N k β
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp6 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `hi)
      (← Lean.Meta.getFVarFromUserName `hk)
      (← Lean.Meta.getFVarFromUserName `hβ)
      (← Lean.Meta.getFVarFromUserName `href)
      (← Lean.Meta.getFVarFromUserName `htol)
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
def HasCIRInitialMarkedBranches (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRForwardMarkedBranch hν hr ht n a q c hs (P t) stationary ε tol p ξ r
      (initialIntervalTimeInclusion t.property.2)

theorem HasCIRInitialIncrements.marked (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ)
    {η Q C N k β : ℝ} (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a (fun t : I => q 0 t.val) (fun t => c 0 t.val) r Q C N k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a Q C k η)
    (h : HasCIRInitialIncrements hν hr n hs a q c P stationary τ (cirIncrementJetTolerance η) p ξ) :
    HasCIRInitialMarkedBranches hν hr n a q c hs P stationary τ (cirIncrementJetTolerance η) p ξ r := by
  refine h.elim fun ε hε => ⟨ε,hε.1,?_⟩
  intro t ht hτ
  let incl := initialIntervalTimeInclusion t.property.2
  exact HasCIRForwardIncrements.marked hν hr ht n a q c hs (P t) stationary ε p ξ r incl
    incl.continuous.measurable hk hβ href htol (hε.2 t ht hτ)

end DufetelleMath.MathematicalFinance
