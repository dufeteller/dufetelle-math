/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedMarketState

/-! Transporting properties without changing the market fixed point. -/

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

local notation "P[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "V[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "U[" n "]" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "D₀[" n "," hs "]" => @cirScalarPriceTimeAlgebraData T hT.le (n+1) hs
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

set_option linter.defProp false in
private noncomputable def liftImp (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    (Good Good' : Mark[n] → X[n] → Prop) :=
  @HasObservedMarketBranchWith.mono X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b g c e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b g c e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r d
    (CIRWeakMarket T (n+1)) _ _ (@cirWeakMarketValue T (n+1)) (cirMarketAlgebraBudget T (n+1)) ε Good Good'

theorem HasCIRPhysicalMarketBranchWith.mono (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    {Good Good' : Mark[n] → X[n] → Prop}
    (h : HasCIRPhysicalMarketBranchWith hν hr hT n hs b g c e M N P H stationary r d ε Good)
    (imp : ∀ w x, Good w x → Good' w x) :
    HasCIRPhysicalMarketBranchWith hν hr hT n hs b g c e M N P H stationary r d ε Good' := by
  have lift := liftImp hν hr hT n hs b g c e M N P H stationary r d ε Good Good'
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `h)
      (← Lean.Meta.getFVarFromUserName `imp)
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
