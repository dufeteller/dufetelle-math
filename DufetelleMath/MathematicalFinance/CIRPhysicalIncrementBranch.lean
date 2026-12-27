/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedMarketState
import DufetelleMath.MathematicalFinance.CIRScalarMomentTraceExt
import DufetelleMath.MathematicalFinance.CIRScalarUnitCenter
import DufetelleMath.MathematicalFinance.CIRObservedIncrementBranch

/-! Analytic observed relative increments on the physical market space. -/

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
/-- The branch and the relative fields with the original unscaled jet norms. -/
def HasCIRPhysicalIncrementBranch (n : ℕ) (hs : 2 ≤ n+1)
    (ε tol : ℝ) (Good : Mark[n] → X[n] → Prop) : Prop :=
  @HasObservedIncrementBranch X[n] Z[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D₀[n,hs] (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n m₀) (cirPairedMomentTrace hν hr hT n m₁)
    (Mark[n]) _ _ (@cirWeakMarketValue T (n+1)) ε Good tol

private theorem inj_read_scalar_moments (n : ℕ) (l k : Z[n])
    (h : ∀ j t i, cirScalarMomentRead hT n j t i l = cirScalarMomentRead hT n j t i k) : l = k :=
  cirUniformScalarPriceTimeSpace_ext hT.le (n+1) (fun j t => h j t 0)

/-- Control of the center flux, required only on the stationary branch. -/
def HasCIRCenterSourceBound (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B)
    (H γ : ℝ) (stationary : Bool) : Prop :=
  stationary = true → ∀ y, P[n] (cirScalarAlgebraUnit hT n hs) (cirScalarAlgebraUnit hT n hs) b g c e y →
    H * @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n y ≤ γ

private noncomputable def liftIncrements (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ) (tol γ : ℝ) (Good : Mark[n] → X[n] → Prop) :=
  @HasObservedMarketBranchWith.increments X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b g c e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b g c e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r d
    (CIRWeakMarket T (n+1)) _ _ (@cirWeakMarketValue T (n+1)) (cirMarketAlgebraBudget T (n+1)) ε
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1))
    (completeSpace_cirPairedEnergyJet hν hr hT.le n) Good tol γ

theorem HasCIRPhysicalMarketBranchWith.increments (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ) (tol γ : ℝ)
    (htol : 0 < tol) (hd : cirMarketAlgebraBudget T (n+1)*ε < d)
    (rad : BanachLSV.IsCIRBranchRadius (cirRescaledMomentBudget ν n) (H*M) (H*N) r d γ)
    (hi : r ≤ BanachLSV.cirIncrementRadius (cirRescaledMomentBudget ν n) tol)
    {Good : Mark[n] → X[n] → Prop}
    (hf : HasCIRCenterSourceBound hν hr hT n hs b g c e H γ stationary)
    (h : HasCIRPhysicalMarketBranchWith hν hr hT n hs b g c e M N P H stationary r d ε Good) :
    HasCIRPhysicalIncrementBranch hν hr hT n hs ε tol Good := by
  have lift := liftIncrements hν hr hT n hs b g c e M N P H stationary r d ε tol γ Good
  have hinj := inj_read_scalar_moments hT n
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp7 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `htol)
      (← Lean.Meta.getFVarFromUserName `hd)
      (← Lean.Meta.getFVarFromUserName `rad)
      (← Lean.Meta.getFVarFromUserName `hi)
      (← Lean.Meta.getFVarFromUserName `hinj)
      (← Lean.Meta.getFVarFromUserName `hf)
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
