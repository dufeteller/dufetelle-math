/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRealizedState
import DufetelleMath.MathematicalFinance.CIRMovingForwardMarket

/-! Realization on the entire analytic solution ball. -/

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
  IsCIRMovingCalibratedFlow hν hr hT n 0 h.surface (h.drifts hb 0) ht hs b hδ ha η Rel[v] x)
local notation "Prop₀[" P "," η "," v "," x "]" => IsCIRMovingAdditiveState
  hν hr hT α hα hδ ha n hs Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] P a (cirIncrementJetTolerance η) v x

/-- The probability marginals, price projection and continuous realization
use the same calibrated fields throughout the analytic solution ball. -/
def HasCIRMovingRealizedMarket (M : ℝ) (P : Eqn) (H K R d ε η : ℝ) : Prop :=
  HasCIRMovingAdditiveBranchWith hν hr hT α hα hδ ha n hs
    Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁]
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H a K R d ε (fun v x => Prop₀[P,η,v,x] ∧ IsCIRMovingPositiveTrace hν hr hT α n x ∧
      IsCIRMovingRealizedState hν hr s hT ht hs h hb η v x)

theorem HasCIRMovingPositiveMarket.realized {N H K R d ε η : ℝ} (hb' : 1 < b)
    (hξ : 0 < ξ) (htol : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ η)
    (hj : HasCIRMovingSourceJet hT.le τ ν rate ξ b a ρ n N)
    (P : Eqn) (he : ∀ j, IsCIRMovingJetEquation hν hr j h.surface (h.drifts hb j) hT.le ht (P j))
    (hpos : HasCIRMovingPositiveMarket hν hr s hT ht hs a ρ b M P H K R d ε (cirIncrementJetTolerance η)) :
    HasCIRMovingRealizedMarket hν hr s hT ht hs h hb M P H K R d ε η := by
  have hf := cirMovingMarketSigned_flow (ε:=η) hν hr hT hs h hb ht hα hδ ha hb' hξ htol hj P 0
    Int.cast_zero (he 0)
  have hstep := cirMovingState_realization hν hr s hT ht hs h hb hb' η
  have imp : ∀ v x, Prop₀[P,η,v,x] → IsCIRMovingPositiveTrace hν hr hT α n x →
      IsCIRMovingRealizedState hν hr s hT ht hs h hb η v x := by
    intro v x h₀ h₁
    have hw : Fw[η] v x := by
      have hz := h₁ 0
      let v' := Rel[v]
      run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
        let args := #[(← Lean.Meta.getFVarFromUserName `v'),
          (← Lean.Meta.getFVarFromUserName `x),
          (← Lean.Meta.getFVarFromUserName `h₀),
          (← Lean.Meta.getFVarFromUserName `hz)]
        let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hf) args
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
    run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
      let args := #[(← Lean.Meta.getFVarFromUserName `v),
        (← Lean.Meta.getFVarFromUserName `x),
        (← Lean.Meta.getFVarFromUserName `h₁),
        (← Lean.Meta.getFVarFromUserName `hw)]
      let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hstep) args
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
  let good := IsCIRMovingRealizedState hν hr s hT ht hs h hb η
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let h ← Lean.Meta.getFVarFromUserName `hpos
    let ty := (← Lean.instantiateMVars (← Lean.Meta.inferType h)).consumeMData
    let .defnInfo info ← Lean.getConstInfo ``HasCIRMovingPositiveMarket
      | throwError "Expected the positive market"
    let positive := info.value.beta ty.getAppArgs
    let extra ← #[`good,`hpos,`imp].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (Lean.mkConst ``HasCIRMovingPositiveBranch.enrich)
      (positive.getAppArgs ++ extra)
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ bad _ _) => throwError "Mismatched market data {bad.getAppNumArgs}"
      | .error _ => throwError "The law and branch are inconsistent"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The calibrated branch has different data"
    return proof

end DufetelleMath.MathematicalFinance
