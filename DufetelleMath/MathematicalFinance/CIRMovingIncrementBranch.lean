/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSignedBranch
import DufetelleMath.MathematicalFinance.CIRMovingSourceBranch
import DufetelleMath.MathematicalFinance.CIRPhysicalIncrementBranch

/-! Analytic scalar increments for the additive moving calibration with its physical solution property. -/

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

/-- Analytic dependence of both scalar increments in the unscaled
uniform price jet norm, with the original physical observations. -/
def HasCIRMovingIncrementBranch (n : ℕ) (hs : 2 ≤ n+1)
    (a : Θ → ℝ → ℝ) (ε tol : ℝ) (Good : CIRWeakMarket T (n+1) → X[n] → Prop) : Prop :=
  @HasObservedIncrementBranch X[n] Z[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (CIRWeakMarket T (n+1)) _ _ (fun v tx => cirWeakMarketValue v tx / a tx.1 tx.2) ε Good tol

private theorem moving_read_injective (n : ℕ) (l k : Z[n])
    (h : ∀ j t i, cirScalarMomentRead hT n j t i l = cirScalarMomentRead hT n j t i k) : l = k :=
  cirUniformScalarPriceTimeSpace_ext hT.le (n+1) (fun j t => h j t 0)

set_option linter.defProp false in
private noncomputable def liftMovingIncrements (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (tol γ : ℝ)
    (Good : CIRWeakMarket T (n+1) → X[n] → Prop) :=
  @HasObservedMarketBranchWith.increments X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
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
    (completeSpace_cirPairedEnergyJet hν hr hT.le n) Good tol γ

theorem HasCIRMovingAdditiveBranchWith.increments (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (tol γ : ℝ)
    (htol : 0 < tol) (hd : K * ε < d)
    (rad : BanachLSV.IsCIRBranchRadius (cirRescaledMomentBudget ν n) (H*M) (H*N) r d γ)
    (hi : r ≤ BanachLSV.cirIncrementRadius (cirRescaledMomentBudget ν n) tol)
    (hf : IsCIRMovingSmallCenter hν hr hT α hα n hs b c d' e H γ)
    (Good : CIRWeakMarket T (n+1) → X[n] → Prop)
    (h : HasCIRMovingAdditiveBranchWith hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε Good) :
    HasCIRMovingIncrementBranch hν hr hT α hδ ha n hs a ε tol Good := by
  have lift := liftMovingIncrements hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε tol γ Good
  have hinj := moving_read_injective hT n
  have hcenter := fun (_ : true = true) => hf
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `htol),
      (← Lean.Meta.getFVarFromUserName `hd),
      (← Lean.Meta.getFVarFromUserName `rad),
      (← Lean.Meta.getFVarFromUserName `hi),
      (← Lean.Meta.getFVarFromUserName `hinj),
      (← Lean.Meta.getFVarFromUserName `hcenter),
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
