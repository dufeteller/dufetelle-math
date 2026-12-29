/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingStateProjection
import DufetelleMath.MathematicalFinance.CIRMovingForwardMarket

/-! Projection for every solution of the analytic moving branch. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : CIRMovingSurfaceAt a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "α" => cirMovingInitialTilt (T := T) hν hr a₀ a₁ r B ξ

variable (hT : 0 < T) (ht : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ} {M b : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT.le (f)
local notation "hα" => cirMovingInitialTilt_upper hν hr s ht
local notation "hδ" => cirMovingInitialTilt_pos hν hr s
local notation "ha" => cirMovingInitialTilt_lower hν hr s ht

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) T)

local notation "B₀" => fun t x => a t x / 2 * Real.sqrt (rate / ν)
local notation "B₁" => fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate / ν)
local notation "C₀" => cirMovingMarketTransport a ρ ν rate ξ
local notation "C₁" => cirMovingMarketCovarianceValue ρ a b ν rate ξ

local notation "Z₀" => CIRWeakMarket T (n+1)
local notation "X" => cirPairedEnergyJet hν hr hT.le n
local notation "Rel[" v "]" => fun tx : Θ × ℝ => cirWeakMarketValue v tx / a tx.1 tx.2

variable (hs : 2 ≤ n+1) (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
local notation "Fw[" η "]" => (fun (v : Z₀) (x : X) =>
  IsCIRMovingCalibratedForward hν hr hT n 0 h.surface (h.drifts hb 0) ht hs b hδ ha η Rel[v] x)
local notation "Prop₀[" P "," η "," v "," x "]" => IsCIRMovingAdditiveState
  hν hr hT α hα hδ ha n hs Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] P a (cirIncrementJetTolerance η) v x

/-- Along the same analytic branch, every solution satisfies both
the joint law and its calibrated scalar projection. -/
def HasCIRMovingProjectedMarket (M : ℝ) (P : Eqn) (H K R d ε η : ℝ) : Prop :=
  HasCIRMovingAdditiveBranchWith hν hr hT α hα hδ ha n hs
    Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁]
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H a K R d ε (fun v x => Prop₀[P,η,v,x] ∧ IsCIRMovingPositiveTrace hν hr hT α n x ∧
      IsCIRMovingProjectedState hν hr s hT ht hs h hb η v x)

theorem HasCIRMovingForwardMarket.projected {H K R d ε η : ℝ} (hb' : 1 < b)
    (P : Eqn) (hf : HasCIRMovingForwardMarket hν hr s hT ht hs h hb M P H K R d ε η) :
    HasCIRMovingProjectedMarket hν hr s hT ht hs h hb M P H K R d ε η := by
  have hn := cirMovingState_projection hν hr s hT ht hs h hb hb' η
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let h ← Lean.Meta.getFVarFromUserName `hf
    let src := (← Lean.instantiateMVars (← Lean.Meta.inferType h)).consumeMData
    let .defnInfo info ← Lean.getConstInfo ``HasCIRMovingForwardMarket
      | throwError "Expected the forward market"
    let positive := info.value.beta src.getAppArgs
    let tg := (← Lean.instantiateMVars (← goal.getType)).consumeMData
    let .defnInfo out ← Lean.getConstInfo ``HasCIRMovingProjectedMarket
      | throwError "Expected the projected market"
    let target := out.value.beta tg.getAppArgs
    let lift := Lean.mkAppN (Lean.mkConst ``HasCIRMovingAdditiveBranchWith.mono)
      (positive.getAppArgs ++ #[target.appArg!,h])
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let .ok (.forallE _ step result _) := Lean.Kernel.check env ctx lift
      | throwError "Branch monotonicity application failed"
    unless Lean.Kernel.isDefEqGuarded env ctx result target do
      throwError "Unexpected property of the branch"
    let goal' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar step
    goal.assign (Lean.mkApp lift goal')
    return some goal'.mvarId!
  intro v x hx
  have hz := hx.2.1
  have hw := hx.2.2
  refine ⟨hx.1,hz,?_⟩
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `v),
      (← Lean.Meta.getFVarFromUserName `x),
      (← Lean.Meta.getFVarFromUserName `hz),
      (← Lean.Meta.getFVarFromUserName `hw)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hn) args
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.other msg) => throwError "{msg}"
      | .error _ => throwError "Kernel rejected the application"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The verified application has a different result type"
    return proof

end DufetelleMath.MathematicalFinance
