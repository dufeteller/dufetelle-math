/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInteriorPathTransfer
import DufetelleMath.MathematicalFinance.CIRCalibratedJetTransfer

/-! Transfer the martingale observation to the analytic calibrated state. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section Observations

variable {W F X Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (δ : Σ M : NormedAddCommGroup Z, @NormedSpace ℝ Z _ M.toSeminormedAddCommGroup)

private theorem strengthen_state (P : W → F → X → Z → Z → Prop)
    (H K : (W × F → X) → (W × F → Z) → (W × F → Z) → Prop)
    (h : HasCIRObservedState σ δ P H)
    (g : ∀ w p x, H x w p → K x w p) :
    HasCIRObservedState σ δ P K := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨f,hf,ho⟩ := h
  exact ⟨f,hf,g _ _ _ ho⟩

end Observations
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "Rel[" n "]" => Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop

local notation "Market[" n "]" => (Mark[n] × C[n])
local notation "Coeff[" n "]" => ContinuousLinearMap.snd ℝ Mark[n] C[n]

local notation "Fin₀" => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
local notation "Path" => (ℝ → ℝ → ℝ)

local notation "Cal[" n "," hs "," ξ "]" =>
  @HasCIRCalibratedPathObservation T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀
local notation "Law[" n "," Q "]" => cirPhysicalStateLaw hν hr hT n Q

local notation "IntLaw[" n "," hs "," ξ "]" =>
  @HasCIRInteriorPathObservation T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀

/-- The state, marginal measures and signed prices of the same analytic
realization are carried by a strictly positive martingale-problem solution. -/
def HasCIRInteriorJetBranch (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) (P : Rel[n]) : Prop :=
  @HasCIRObservedState Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n] P
    (fun x w p => IntLaw[n,hs,ξ] a q c r Q Coeff[n] w p (fun y => Law[n,Q] (x y)))

def HasCIRInteriorJetTransfer (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) : Prop :=
  ∀ (P : Rel[n]), HasCIRCalibratedJetBranch hν hr hT n hs a ξ q c r Q P →
    HasCIRInteriorJetBranch hν hr hT n hs a ξ q c r Q P

theorem cirInteriorJetTransfer (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path)
    {r₀ δ : ℝ} (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r₀ δ)
    (hc : IsCIRBoundedMultiplier (fun z : ℝ × ℝ => c 0 z.1 z.2)) :
    HasCIRInteriorJetTransfer hν hr hT n hs a ξ q c r Q := by
  intro P h
  have lift := @strengthen_state Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n]
  let e := Coeff[n]
  let H := fun (x : Market[n] → X[n]) (w p : Market[n] → Z[n]) =>
    Cal[n,hs,ξ] a q c r Q e w p (fun y => Law[n,Q] (x y))
  let K := fun (x : Market[n] → X[n]) (w p : Market[n] → Z[n]) =>
    IntLaw[n,hs,ξ] a q c r Q e w p (fun y => Law[n,Q] (x y))
  have imp := @cirInteriorPathTransfer T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀
    a q c r Q e r₀ δ hball hc
  have g (w p : Market[n] → Z[n]) (x : Market[n] → X[n]) := imp w p (fun y => Law[n,Q] (x y))
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`P,`H,`K,`h,`g].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
