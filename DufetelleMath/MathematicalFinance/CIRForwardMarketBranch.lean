/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityMarketBranch
import DufetelleMath.MathematicalFinance.CIRForwardStateMarginal

/-! Joint forward equation on the analytic market branch. -/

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

/-- The analytic branch has a physical probability curve that solves the
joint forward equation and its projected log-price equation. -/
def HasCIRForwardMarketBranch (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ)
    (stationary : Bool) (r d ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) : Prop :=
  HasCIRPhysicalMarketBranchWith hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C) R H stationary r d ε
    (fun h x => ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst))

theorem HasCIRProbabilityMarketBranch.forward (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ)
    (stationary : Bool) (r d ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ)
    (hp : IsCIRRegularReference ν rate T p)
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ t x, |c 0 t x| ≤ L)
    {M N : ℝ} (hq : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) q (n+1) M)
    (hjet : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) c (n+2) N)
    (hrf : HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (R 0))
    (br : HasCIRProbabilityMarketBranch hν hr hT n a q c hs Q C R H stationary r d ε tol p) :
    HasCIRForwardMarketBranch hν hr hT n a q c hs Q C R H stationary r d ε tol p ξ := by
  have imp (h : Mark) (x : X) (hx : (HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) :
      ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst) := by
    have h₀ := HasCIRSignedWitnesses.forward hν hr hT n a q c hs ξ p stationary R hq hjet hrf hp hc
      tol h x hx.1.1 hx.1.2 hx.2
    exact ⟨hx,h₀,HasCIRForwardState.marginal hν hr hT n a q c hs ξ p hq hjet h x h₀⟩
  have lift := HasCIRPhysicalMarketBranchWith.mono hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C)
    R H stationary r d ε (Good := fun h x => (HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x)
    (Good' := fun h x => ((HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x) ∧ IsCIRProbabilityState hν hr hT n p x) ∧
        HasCIRForwardState hν hr hT n a c hs ξ p h x ∧
        IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
          (fun t => (cirPhysicalStateLaw hν hr hT n p x t).map Prod.fst))
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `br)
      (← Lean.Meta.getFVarFromUserName `imp)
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
