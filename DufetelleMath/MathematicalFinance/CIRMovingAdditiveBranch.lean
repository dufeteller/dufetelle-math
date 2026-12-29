/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSourceBranch
import DufetelleMath.MathematicalFinance.CIRMovingUniformEmbedding
import DufetelleMath.MathematicalFinance.CIRPhysicalMarketBranch

/-! Analyticity for additive weak market perturbations, with pointwise normalization by the reference surface. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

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

/-- Bounded linear embedding of market data, analytic dependence of the state,
local uniqueness, and a quadratic remainder in the physical norm. -/
def HasCIRMovingAdditiveBranch (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) : Prop :=
  @HasObservedMarketBranch X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα z p b c d' e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d' e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H true r d
    (CIRWeakMarket T (n+1)) _ _ (fun v tx => cirWeakMarketValue v tx / a tx.1 tx.2) K ε

set_option linter.defProp false in
private noncomputable def liftMovingAdditive (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) :=
  @hasObservedMarketBranch X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα z p b c d' e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d' e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H true r d
    (CIRWeakMarket T (n+1)) _ _ (fun v tx => cirWeakMarketValue v tx / a tx.1 tx.2) K ε

theorem HasCIRMovingSourceBranch.additive (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (a : Θ → ℝ → ℝ) (K : ℝ) (r d ε : ℝ) (he : 0 < ε)
    (hd : K*ε < d)
    (market : HasCIRMovingMarketEmbedding hT.le hs a K)
    (solution : HasCIRMovingSourceBranch hν hr hT α hα hδ ha n hs b c d' e M N P H r d) :
    HasCIRMovingAdditiveBranch hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε := by
  have lift := liftMovingAdditive hν hr hT α hα hδ ha n hs b c d' e M N P H a K r d ε
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp4 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `he)
      (← Lean.Meta.getFVarFromUserName `hd)
      (← Lean.Meta.getFVarFromUserName `solution)
      (← Lean.Meta.getFVarFromUserName `market)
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
