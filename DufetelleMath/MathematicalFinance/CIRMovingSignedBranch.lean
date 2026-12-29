/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSignedWitnesses
import DufetelleMath.MathematicalFinance.CIRMovingAdditiveBranch
import DufetelleMath.MathematicalFinance.CIRObservedMarketProperty

/-! The full additive branch retains all signed observations once the inverse radius meets the increment bound. -/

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

def HasCIRMovingAdditiveBranchWith (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ)
    (Good : CIRWeakMarket T (n+1) → X[n] → Prop) : Prop :=
  @HasObservedMarketBranchWith X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα z p b c d' e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d' e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H true r d
    (CIRWeakMarket T (n+1)) _ _ (fun v tx => cirWeakMarketValue v tx / a tx.1 tx.2) K ε Good

/-- The parameter of the signed relative equation is the actual
additive variation divided by the unperturbed variance. -/
def IsCIRMovingAdditiveState (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B)
    (P : Eqn) (a : Θ → ℝ → ℝ) (tol : ℝ) (v : CIRWeakMarket T (n+1)) (x : X[n]) : Prop :=
  IsCIRMovingSignedState hν hr hT α hα hδ ha n hs b c d' e P tol
    (fun tx => cirWeakMarketValue v tx / a tx.1 tx.2) x

set_option linter.defProp false in
private noncomputable def liftSignedMoving (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (tol γ : ℝ) :=
  @HasObservedMarketBranch.signed X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα z p b c d' e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d' e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H true r d
    (CIRWeakMarket T (n+1)) _ _ (fun v tx => cirWeakMarketValue v tx / a tx.1 tx.2) K ε
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1))
    (completeSpace_cirPairedEnergyJet hν hr hT.le n) tol γ

theorem HasCIRMovingAdditiveBranch.signed (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (tol γ : ℝ)
    (htol : 0 < tol) (hd : K * ε < d)
    (rad : BanachLSV.IsCIRBranchRadius (cirRescaledMomentBudget ν n) (H*M) (H*N) r d γ)
    (hi : r ≤ BanachLSV.cirIncrementRadius (cirRescaledMomentBudget ν n) tol)
    (h : HasCIRMovingAdditiveBranch hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε) :
    HasCIRMovingAdditiveBranchWith hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε
      (IsCIRMovingAdditiveState hν hr hT α hα hδ ha n hs b c d' e P a tol) := by
  have lift := liftSignedMoving hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε tol γ
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `htol),
      (← Lean.Meta.getFVarFromUserName `hd),
      (← Lean.Meta.getFVarFromUserName `rad),
      (← Lean.Meta.getFVarFromUserName `hi),
      (← Lean.Meta.getFVarFromUserName `h)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) args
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
