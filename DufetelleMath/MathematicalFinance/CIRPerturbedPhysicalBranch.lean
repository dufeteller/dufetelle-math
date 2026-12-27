/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedPerturbedBranch
import DufetelleMath.MathematicalFinance.CIRTotalSourceCorrection
import DufetelleMath.MathematicalFinance.CIRPhysicalSourceBranch
import DufetelleMath.MathematicalFinance.CIRPairedMarkedMoment

/-! The two-weight normalized fixed point for perturbations of the factor law. -/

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

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "V[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × V[n] × V[n])
local notation "R[" n "]" => @IsCIRTotalSourceCorrection ν rate T hν hr hT ι₀ ι₁ n
local notation "a[" a₀ "]" => cirNormalizedPriceFactor ν rate a₀
local notation "b[" a₀ "," ξ "]" => ξ * Real.sqrt (a₀ * rate / ν)
local notation "t₀" => max 1 (Real.sqrt T) * Real.sqrt ((cirEnergyMeasure ν rate 0 false).real univ)
local notation "φ[" n "]" => (ContinuousLinearMap.fst ℝ V[n] V[n]).comp
  (ContinuousLinearMap.snd ℝ (cirFactorDirections T) (V[n] × V[n]))

/-- Analytic local branch with physical moment identities, the complete
normalized sources and the signed action of the two-weight inverse. -/
def HasCIRPerturbedPhysicalBranch (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ)
    (q c : B) (Q C : ℝ) (P : Eqn) (H : ℝ) (stationary : Bool) (r : ℝ) : Prop :=
  @HasObservedPerturbedBranch X[n] Z[n] J[n] C[n] V[n] (Θ × ℝ) (Fin (n+1+1)) _ _ _ _
    ν rate T E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) 0 (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun j t (u : X[n]) => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j u.val.1).val.1 t)
    cirJointVarianceValue φ[n] (cirMarkedMomentBudget ν (n+1)) t₀
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p
      (cirConstantCoefficientJet a[a₀]) (cirPriceSourceValueJet a[a₀] q) c (cirCovarianceSourceValueJet c q))
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x
      (cirConstantCoefficientJet a[a₀]) (cirPriceSourceValueJet a[a₀] q) c (cirCovarianceSourceValueJet c q))
    (cirPairedPureSourceBudget hν hr n a[a₀] Q C)
    (cirPairedPhysicalSourceBudget ν rate n a[a₀] Q C)
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r
    (R[n] a[a₀] q c b[a₀,ξ] ξ)

set_option linter.defProp false in
private noncomputable def liftPerturbedPhysicalBranch (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ)
    (q c : B) (Q C : ℝ) (P : Eqn) (H : ℝ) (stationary : Bool) (r : ℝ) (d ε : ℝ) :=
  @hasObservedPerturbedBranch X[n] Z[n] J[n] C[n] V[n] (Θ × ℝ) (Fin (n+1+1)) _ _ _ _
    ν rate T E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) 0 (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun j t (u : X[n]) => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j u.val.1).val.1 t)
    cirJointVarianceValue φ[n] (cirMarkedMomentBudget ν (n+1)) t₀
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p
      (cirConstantCoefficientJet a[a₀]) (cirPriceSourceValueJet a[a₀] q) c (cirCovarianceSourceValueJet c q))
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x
      (cirConstantCoefficientJet a[a₀]) (cirPriceSourceValueJet a[a₀] q) c (cirCovarianceSourceValueJet c q))
    (cirPairedPureSourceBudget hν hr n a[a₀] Q C)
    (cirPairedPhysicalSourceBudget ν rate n a[a₀] Q C)
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r
    (R[n] a[a₀] q c b[a₀,ξ] ξ)
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1))
    (completeSpace_cirPairedEnergyJet hν hr hT.le n) d ε

/-- The extra nonlinear sources vanish at the reference parameters, so
the same center test and radius budgets suffice for the continuation. -/
theorem cirPairedEnergyJet_perturbedPhysicalBranch (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ)
    (q c : B) (Q C : ℝ) (P : Eqn) (H : ℝ) (stationary : Bool) (r : ℝ) (d ε : ℝ)
    (hn : 2 ≤ n) (hq : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) q (n+1) Q)
    (hc : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) c (n+2) C)
    (radius : BanachLSV.IsCIRQuadraticRadius (cirRescaledMomentBudget ν n)
      (H*cirPairedPureSourceBudget hν hr n a[a₀] Q C)
      (H*cirPairedPhysicalSourceBudget ν rate n a[a₀] Q C) r d ε)
    (solution : HasCIRStateSolutionMap hν hr hT.le n P H)
    (center : IsCIRSmallCenter hν hr hT n hs (cirConstantCoefficientJet a[a₀])
      (cirPriceSourceValueJet a[a₀] q) c (cirCovarianceSourceValueJet c q) H stationary ε) :
    HasCIRPerturbedPhysicalBranch hν hr hT n hs a₀ ξ q c Q C P H stationary r := by
  have lift := liftPerturbedPhysicalBranch hν hr hT n hs a₀ ξ q c Q C P H stationary r d ε
  have hp := cirPairedEnergyJet_marginalMoment hν hr hT n
  have hk := cirPairedEnergyJet_factorMoment hν hr hT n
  have hm := cirPairedEnergyJet_markedMoment hν hr hT n le_rfl
  have ref := hasCIRReferenceSources_of_jets hν hr hT.le n hn a₀ hq hc
  have hS := HasCIRReferenceSources.linearPure hν hr hT n a₀ q c Q C ref
  have hB := HasCIRReferenceSources.bilinearProduct hν hr hT n a₀ q c Q C ref
  have hG := cirPairedEnergyJet_totalSourceCorrection hν hr hT n hn a₀ ξ hq hc
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[
      `radius,`hp,`hk,`hm,`hS,`hB,`solution,`hG,`center].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) vars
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
