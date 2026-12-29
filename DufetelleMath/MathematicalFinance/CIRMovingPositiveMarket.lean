/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPositiveBranch
import DufetelleMath.MathematicalFinance.CIRMovingMarketSigned
import DufetelleMath.MathematicalFinance.CIRMovingAdditiveMarket

/-! The small moving branch for a regular market retains its signed solution and nonnegative density. -/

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

/-- Additive weak-market branch with nonnegative density and signed data
for every fixed point in the prescribed ball. -/
def HasCIRMovingPositiveMarket (hs : 2 ≤ n+1) (a ρ : Θ → ℝ → ℝ) (b M : ℝ)
    (P : Eqn) (H K R d ε tol : ℝ) : Prop :=
  HasCIRMovingPositiveBranch hν hr hT α hα hδ ha n hs
    (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)])
    (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)])
    (Jet[cirMovingMarketTransport a ρ ν rate ξ])
    (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ])
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H a K R d ε tol

theorem HasCIRMovingAdditiveMarket.positive (hs : 2 ≤ n+1)
    (h : CIRMovingMarketData n a ρ a₀ a₁ r) (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
    (P : Eqn) (he : ∀ j, IsCIRMovingJetEquation hν hr j h.surface (h.drifts hb j) hT.le ht (P j))
    (hξ : 0 < ξ) {H K R d ε γ η : ℝ} (hd : K * ε < d) (hη : 0 < η)
    (htol : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ η)
    (hj : HasCIRMovingSourceJet hT.le τ ν rate ξ b a ρ n M)
    (rad : IsCIRMovingBranchRadius hν hr n M H R d γ)
    (hi : R ≤ BanachLSV.cirIncrementRadius (cirRescaledMomentBudget ν n) (cirIncrementJetTolerance η))
    (hsln : HasCIRMovingAdditiveMarket hν hr s hT ht hs a ρ b M P H K R d ε) :
    HasCIRMovingPositiveMarket hν hr s hT ht hs a ρ b M P H K R d ε (cirIncrementJetTolerance η) := by
  have htolerance := cirIncrementJetTolerance_pos hη
  -- Extract the fully instantiated branch in the conclusion. This keeps
  -- both the source budgets and all graph instances identical.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let target ← Lean.instantiateMVars (← goal.getType)
    let ty := target.consumeMData
    unless ty.isAppOf ``HasCIRMovingPositiveMarket do
      throwError "Unexpected market head {ty.getAppFn.constName?}"
    let .defnInfo info ← Lean.getConstInfo ``HasCIRMovingPositiveMarket
      | throwError "Expected a market definition"
    let branch := info.value.beta ty.getAppArgs
    let extra ← #[`γ,`htolerance,`hd,`rad,`hi,`hsln].mapM Lean.Meta.getFVarFromUserName
    let app := Lean.mkAppN (Lean.mkConst ``HasCIRMovingAdditiveBranch.positive)
      (branch.getAppArgs ++ extra)
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let final ← match Lean.Kernel.check env ctx app with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ bad _ _) => throwError "Invalid bound {bad.getAppNumArgs}"
      | .error _ => throwError "The signed bounds do not match the additive branch"
    let .forallE _ step result _ := final
      | throwError "Expected the final implication"
    unless Lean.Kernel.isDefEqGuarded env ctx result target do
      throwError "Different market branch"
    let imp ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar step
    goal.assign (Lean.mkApp app imp)
    return some imp.mvarId!
  intro w x hw j
  have hn := cirMovingMarketSigned_nonneg hν hr hT hs h hb ht hα hδ ha hξ htol hj P j (he j)
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `w),
      (← Lean.Meta.getFVarFromUserName `x),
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
