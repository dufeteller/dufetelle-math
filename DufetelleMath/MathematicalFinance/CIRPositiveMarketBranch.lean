/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarketStatePositivity
import DufetelleMath.MathematicalFinance.CIRSignedMarketBranchLift
import DufetelleMath.MathematicalFinance.CIRPhysicalMarketProperty

/-! The analytic market branch, with nonnegativity and calibration at the actual state. -/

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
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Rep[" hs "," z "," t "]" =>
  scalarPriceRepresentative hT.le hs z (clampTimeInterval hT.le t)

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "U" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "Mark" => CIRWeakMarket T (n+1)
local notation "Graph" => cirEnergyJetGraph (ν := ν) (rate := rate) hT.le false j
local notation "Zero" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) false j
local notation "Tr" => cirJetTrace (ν := ν) (rate := rate) hT.le false j

local notation "Pure" => cirPairedPureSourceBudget hν hr n A
local notation "ProdBound" => cirPairedPhysicalSourceBudget ν rate n A
local notation "B₀" => cirConstantCoefficientJet A

/-- Every solution in the original uniqueness ball has the actual
calibration profiles and nonnegative total traces in both weights. -/
def HasCIRPositiveMarketBranch (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ)
    (stationary : Bool) (r d ε tol : ℝ) : Prop :=
  HasCIRPhysicalMarketBranchWith hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C) R H stationary r d ε
    (fun h x => HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
      IsCIRNonnegativeState hν hr hT n x)

theorem HasCIRReferenceMarketBranch.positive (hs : 2 ≤ n+1) (ξ : ℝ) {Q C κ β δ : ℝ}
    (stationary : Bool) (R : Eqn) (H r d ε γ : ℝ)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : HasCIRLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c κ β stationary (R 0))
    (he : 0 < δ) (htol : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C κ δ)
    (hd : cirMarketAlgebraBudget T (n+1)*ε < d)
    (rad : IsCIRPhysicalBranchRadius hν hr n a Q C H r d γ)
    (hi : r ≤ cirIncrementRadius (cirRescaledMomentBudget ν n) (cirIncrementJetTolerance δ))
    (sol : HasCIRReferenceMarketBranch hν hr hT n hs a q c Q C R H stationary r d ε) :
    HasCIRPositiveMarketBranch hν hr hT n a q c hs Q C R H stationary r d ε (cirIncrementJetTolerance δ) := by
  let tol := cirIncrementJetTolerance δ
  have br := HasCIRPhysicalMarketBranch.signed hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C)
    R H stationary r d ε tol γ (cirIncrementJetTolerance_pos he) hd rad hi sol
  have imp (h : Mark) (x : X)
      (hx : IsCIRSignedMarketState hν hr hT n hs B₀ D c E R stationary tol h x) :
      HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x := by
    have hw := IsCIRSignedMarketState.witnesses hν hr hT n hs B₀ D c E R stationary tol h x hx
    exact ⟨hw,HasCIRSignedWitnesses.nonneg hν hr hT n a q c hs ξ stationary R hq hc
      hκ hβ hrf he htol h x hw⟩
  have lift := HasCIRPhysicalMarketBranchWith.mono hν hr hT n hs B₀ D c E (Pure Q C) (ProdBound Q C)
    R H stationary r d ε (Good := IsCIRSignedMarketState hν hr hT n hs B₀ D c E R stationary tol)
    (Good' := fun h x => HasCIRSignedWitnesses hν hr hT n hs B₀ D c E R stationary tol h x ∧
        IsCIRNonnegativeState hν hr hT n x)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `br)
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
