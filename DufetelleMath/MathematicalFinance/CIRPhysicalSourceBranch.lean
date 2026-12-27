/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalFluxExpansion
import DufetelleMath.MathematicalFinance.CIRPhysicalBranchRadius
import DufetelleMath.MathematicalFinance.CIRObservedSourceBranch
import DufetelleMath.MathematicalFinance.CIRScalarUnitCenter

/-! The nonlinear fixed point with all physical source and state coordinates. -/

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
local notation "O[" n "," hs "]" => cirScalarAlgebraUnit hT n hs
local notation "F[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n

/-- Analytic dependence and local uniqueness in the state for the normalized
two-weight fixed point. The parameter is the relative scalar market perturbation. -/
def HasCIRPhysicalSourceBranch (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d : ℝ) : Prop :=
  @HasObservedSourceBranch X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b c d' e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d' e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r d

set_option linter.defProp false in
private noncomputable def liftPhysicalBranch (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ) :=
  @hasObservedSourceBranch X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b c d' e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d' e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r d
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1))
    (completeSpace_cirPairedEnergyJet hν hr hT.le n) ε

/-- For the stationary branch the prescribed paired flux must obey the small
forcing bound at the unit profile. For the compensated branch the forcing is zero. -/
def IsCIRSmallCenter (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (H : ℝ)
    (stationary : Bool) (ε : ℝ) : Prop :=
  stationary = true → ∀ y : J[n], @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
    O[n,hs] O[n,hs] b c d' e y → H*F[n] y ≤ ε

theorem hasCIRPhysicalSourceBranch_of_expansion (n : ℕ) (hs : 2 ≤ n+1) (b c d' e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    (radius : BanachLSV.IsCIRBranchRadius (cirRescaledMomentBudget ν n) (H*M) (H*N) r d ε)
    (expansion : HasCIRPhysicalFluxExpansion hν hr hT n hs b c d' e M N)
    (solution : HasCIRStateSolutionMap hν hr hT.le n P H)
    (center : IsCIRSmallCenter hν hr hT n hs b c d' e H stationary ε) :
    HasCIRPhysicalSourceBranch hν hr hT n hs b c d' e M N P H stationary r d := by
  have lift := liftPhysicalBranch hν hr hT n hs b c d' e M N P H stationary r d ε
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp4 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `radius)
      (← Lean.Meta.getFVarFromUserName `expansion)
      (← Lean.Meta.getFVarFromUserName `solution)
      (← Lean.Meta.getFVarFromUserName `center)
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

/-- Physical branch at the price and covariance coefficients of a reference. -/
def HasCIRReferenceBranch (n : ℕ) (hs : 2 ≤ n+1) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d : ℝ) : Prop :=
  let a := cirNormalizedPriceFactor ν rate a₀
  HasCIRPhysicalSourceBranch hν hr hT n hs (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
    c (cirCovarianceSourceValueJet c q) (cirPairedPureSourceBudget hν hr n a Q C)
    (cirPairedPhysicalSourceBudget ν rate n a Q C) P H stationary r d

theorem HasCIRReferenceSources.branch (n : ℕ) (hs : 2 ≤ n+1)
    (a₀ : ℝ) (q c : B) (Q C : ℝ) (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    (h : HasCIRReferenceSources hν hr hT.le n a₀ q c Q C)
    (radius : IsCIRPhysicalBranchRadius hν hr n a₀ Q C H r d ε)
    (solution : HasCIRStateSolutionMap hν hr hT.le n P H)
    (center : IsCIRSmallCenter hν hr hT n hs (cirConstantCoefficientJet (cirNormalizedPriceFactor ν rate a₀))
      (cirPriceSourceValueJet (cirNormalizedPriceFactor ν rate a₀) q) c (cirCovarianceSourceValueJet c q)
      H stationary ε) :
    HasCIRReferenceBranch hν hr hT n hs a₀ q c Q C P H stationary r d :=
  hasCIRPhysicalSourceBranch_of_expansion hν hr hT n hs _ _ _ _ _ _ P H stationary r d ε radius
    (HasCIRReferenceSources.physicalFluxExpansion hν hr hT n hs a₀ q c Q C h) solution center

end DufetelleMath.MathematicalFinance
