/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingTransfer
import Foundations.Analysis.ObservedAnalyticPair
import DufetelleMath.MathematicalFinance.CIRPerturbedSignedWitnesses

/-! Marked adjoint on the same analytic branch as the physical state. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "Rel[" n "]" => Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop

local notation "Market[" n "]" => (Mark[n] × C[n])
local notation "Coeff[" n "]" => ContinuousLinearMap.snd ℝ Mark[n] C[n]
local notation "j₀" => ((0 : ℤ) : ℝ)
local notation "Obs[" n "," hs "," ξ "]" =>
  @HasCIRPricingObservation T Market[n] _ _ (n+1) hT.le hs ν rate hν hr ξ j₀ (ι₀ 0)

/-- The price uses the two scalar functions of the realized state itself,
including the moving coefficients and the full coefficient perturbation. -/
def HasCIRPricedPerturbedJetBranch (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (P : Rel[n]) : Prop :=
  @HasObservedAnalyticPair Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n] P
    (Obs[n,hs,ξ] a q c r Coeff[n])

local notation "At[" T₀ "," q "]" => (fun i : Icc (0 : ℝ) T₀ => q 0 i.val)

def HasCIRPricedJetTransfer (n : ℕ) (hs : 2 ≤ n+1) : Prop :=
  ∀ {T₀ a ξ Q C₀ N κ β ε : ℝ} {q c : B} {r : Icc (0 : ℝ) T₀ → ℝ → ℝ} (hi : T ≤ T₀),
    0 < κ → 0 ≤ β →
    HasCIRFrozenBand hν hr ξ j₀ a At[T₀,q] At[T₀,c] r Q C₀ N κ β →
    IsCIRLightTolerance hν hr ξ j₀ a Q C₀ κ ε → HasCIRReferencePriceBounds T q c →
    ∀ P : Rel[n], HasCIRPerturbedJetBranch hν hr hT n P →
    (∀ w u x b d, P w u x b d → IsCIRIncrementBound hT n b d (cirIncrementJetTolerance ε)) →
      HasCIRPricedPerturbedJetBranch hν hr hT n hs a ξ q c (r ∘ initialIntervalTimeInclusion hi) P

include ν rate T hν hr hT ι₀ ι₁ in
theorem cirPricedJetTransfer (n : ℕ) (hs : 2 ≤ n+1) :
    HasCIRPricedJetTransfer hν hr hT n hs := by
  intro T₀ a ξ Q C₀ N κ β ε q c r hi hκ hβ hb ht hm P br hsize
  let e := Coeff[n]
  let H := Obs[n,hs,ξ] a q c (r ∘ initialIntervalTimeInclusion hi) e
  have lift := @hasObservedAnalyticPair Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n]
  let tol := cirIncrementJetTolerance ε
  have hA := @cirPricingTransfer T Market[n] _ _ (n+1) hT.le hs ν rate hν hr ξ j₀ (ι₀ 0)
  have hB := @hA T₀ a Q C₀ N κ β ε q c r hi hκ hβ hb ht hm e
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`P,`H,`tol,`br,`hsize,`hB].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) vars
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
