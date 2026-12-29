/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPositiveBranch

/-! Further physical consequences of signed observations are preserved on the analytic branch. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

variable {δ : ℝ} (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4) (hδ : 0 < δ) (ha : ∀ t, δ ≤ α t)

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "G₀[" n "," x "," j "]" => cirEnergyJetCoord hν hr hT.le false ((n)+1) 0 j (x).val.1

/-- Retain all signed observations and positivity when adding a
consequence for each physical solution of the same analytic branch. -/
theorem HasCIRMovingPositiveBranch.enrich (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε tol : ℝ)
    (Good : Mark[n] → X[n] → Prop)
    (h : HasCIRMovingPositiveBranch hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε tol)
    (imp : ∀ v x, IsCIRMovingAdditiveState hν hr hT α hα hδ ha n hs b c d' e P a tol v x →
      IsCIRMovingPositiveTrace hν hr hT α n x → Good v x) :
    HasCIRMovingAdditiveBranchWith hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε
      (fun v x => IsCIRMovingAdditiveState hν hr hT α hα hδ ha n hs b c d' e P a tol v x ∧
        IsCIRMovingPositiveTrace hν hr hT α n x ∧ Good v x) := by
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let h ← Lean.Meta.getFVarFromUserName `h
    let src := (← Lean.instantiateMVars (← Lean.Meta.inferType h)).consumeMData
    let .defnInfo info ← Lean.getConstInfo ``HasCIRMovingPositiveBranch
      | throwError "Expected the positive branch"
    let positive := info.value.beta src.getAppArgs
    let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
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
  exact ⟨hx.1,hx.2,imp v x hx.1 hx.2⟩

end DufetelleMath.MathematicalFinance
