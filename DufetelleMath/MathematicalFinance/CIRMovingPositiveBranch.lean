/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingBranchProperty

/-! Preserve the analytic additive branch and its physical witnesses with nonnegative continuous traces. -/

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

def IsCIRMovingPositiveTrace (n : ℕ) (x : X[n]) : Prop :=
  ∀ (j : ℤ) (t : Θ), ∀ᵐ z ∂μ[j], 0 ≤ Real.exp (α t * z.2/2) + (G₀[n,x,j]).val.1 t z

/-- Nonnegative total traces accompany the signed physical equations for
every solution in the same branch ball, for each additive variation. -/
def HasCIRMovingPositiveBranch (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (tol : ℝ) : Prop :=
  HasCIRMovingAdditiveBranchWith hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε
    (fun v x => IsCIRMovingAdditiveState hν hr hT α hα hδ ha n hs b c d' e P a tol v x ∧
      IsCIRMovingPositiveTrace hν hr hT α n x)

theorem HasCIRMovingAdditiveBranch.positive (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (tol γ : ℝ)
    (htol : 0 < tol) (hd : K * ε < d)
    (rad : BanachLSV.IsCIRBranchRadius (cirRescaledMomentBudget ν n) (H*M) (H*N) r d γ)
    (hi : r ≤ BanachLSV.cirIncrementRadius (cirRescaledMomentBudget ν n) tol)
    (h : HasCIRMovingAdditiveBranch hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε)
    (hn : ∀ (w : Θ × ℝ → ℝ) (x : X[n]),
      IsCIRMovingSignedState hν hr hT α hα hδ ha n hs b c d' e P tol w x →
      IsCIRMovingPositiveTrace hν hr hT α n x) :
    HasCIRMovingPositiveBranch hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε tol := by
  -- Reuse the parameters of the given branch without re-inferring the
  -- dependent graph instances in the two applications.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let h ← Lean.Meta.getFVarFromUserName `h
    let params := (← Lean.instantiateMVars (← Lean.Meta.inferType h)).getAppArgs
    let args ← #[`tol,`γ,`htol,`hd,`rad,`hi,`h].mapM Lean.Meta.getFVarFromUserName
    let signed := Lean.mkAppN (Lean.mkConst ``HasCIRMovingAdditiveBranch.signed) (params ++ args)
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let .ok signedType := Lean.Kernel.check env ctx signed
      | throwError "Signed branch application failed"
    let target ← Lean.instantiateMVars (← goal.getType)
    let some ty ← Lean.Meta.unfoldDefinition? target
      | throwError "Expected the positive branch"
    let lift := Lean.mkAppN (Lean.mkConst ``HasCIRMovingAdditiveBranchWith.mono)
      (params ++ #[signedType.appArg!,ty.appArg!,signed])
    let .ok (.forallE _ step result _) := Lean.Kernel.check env ctx lift
      | throwError "Branch monotonicity application failed"
    unless Lean.Kernel.isDefEqGuarded env ctx result target do
      throwError "Unexpected property of the branch"
    let imp ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar step
    goal.assign (Lean.mkApp lift imp)
    return some imp.mvarId!
  intro v x hx
  exact ⟨hx,hn (fun tx => cirWeakMarketValue v tx / a tx.1 tx.2) x hx⟩

end DufetelleMath.MathematicalFinance
