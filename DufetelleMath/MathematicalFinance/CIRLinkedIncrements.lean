/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinkedState
import DufetelleMath.MathematicalFinance.CIRPinnedMarketBranch

/-! Identification of the analytic increments with the locally unique solution. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "Mark" => CIRWeakMarket T (n+1)

local notation "Pure" => cirPairedPureSourceBudget hν hr n A
local notation "ProdBound" => cirPairedPhysicalSourceBudget ν rate n A
local notation "B₀" => cirConstantCoefficientJet A

private theorem linked_of_pin {W Y : Type}
    (Good : W → Y → Prop) (Base Result : (W → Y → Prop) → Prop)
    (pin : Base Good → ∃ u : W → Y, Base (fun w x => Good w x ∧ x = u w))
    (lift : ∀ P : W → Y → Prop, Base P → Result P)
    (h : Base Good) : HasCommonMarketState Good Base Result :=
  (pin h).elim fun u hu => ⟨u,hu,lift _ hu⟩

theorem HasCIRForwardMarketBranch.linkedIncrements (hs : 2 ≤ n+1) (Q C : ℝ)
    (R : Eqn) (H : ℝ) (stationary : Bool) (r d ε tol γ : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ)
    (htol : 0 < tol) (hd : cirMarketAlgebraBudget T (n+1)*ε < d)
    (rad : IsCIRPhysicalBranchRadius hν hr n a Q C H r d γ)
    (hi : r ≤ cirIncrementRadius (cirRescaledMomentBudget ν n) tol)
    (hf : HasCIRCenterSourceBound hν hr hT n hs B₀ D c E H γ stationary)
    (h : HasCIRForwardMarketBranch hν hr hT n a q c hs Q C R H stationary r d ε tol p ξ) :
    HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε tol p ξ
      (HasCIRPhysicalIncrementBranch hν hr hT n hs ε tol) := by
  let Good := IsCIRForwardMarketState hν hr hT n a q c hs R stationary tol p ξ
  let Base := HasCIRPhysicalMarketBranchWith hν hr hT n hs B₀ D c E
    (Pure Q C) (ProdBound Q C) R H stationary r d ε
  have move := linked_of_pin Good Base (HasCIRPhysicalIncrementBranch hν hr hT n hs ε tol)
  have pin := @HasCIRPhysicalMarketBranchWith.pin ν rate T hν hr hT ι₀ ι₁
    n hs B₀ D c E (Pure Q C) (ProdBound Q C) R H stationary r d ε Good
  have inc := @HasCIRPhysicalMarketBranchWith.increments ν rate T hν hr hT ι₀ ι₁
    n hs B₀ D c E (Pure Q C) (ProdBound Q C) R H stationary r d ε tol γ
  have lift := fun (G : Mark → X → Prop) => @inc htol hd rad hi G hf
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp3 (← Lean.Meta.getFVarFromUserName `move)
      (← Lean.Meta.getFVarFromUserName `pin)
      (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `h)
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
