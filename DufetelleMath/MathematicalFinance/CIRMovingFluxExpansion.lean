/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPureOperator
import DufetelleMath.MathematicalFinance.CIRMovingProductOperator
import DufetelleMath.MathematicalFinance.CIRMovingInitialExpansion
import DufetelleMath.MathematicalFinance.CIRPhysicalFluxExpansion

/-! The moving physical source channels as an analytic map into the paired flux space. -/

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

/-- The moments and both channels are identified in the physical jets, with
operator bounds, the full derivative, and two estimates on the joint remainder. -/
def HasCIRMovingFluxExpansion (n : ℕ) (hs : 2 ≤ n+1) (b c d e : B) (M N : ℝ) : Prop :=
  @HasObservedJointFluxExpansion X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα z p b c d e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d e) M N

set_option linter.defProp false in
private noncomputable def liftMovingFluxExpansion (n : ℕ) (hs : 2 ≤ n+1) (b c d e : B) (M N : ℝ) :=
  @hasObservedJointFluxExpansion X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeMarginalScalarMomentProfiles hν hr).1))
    (cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha (cirRelativeFactorScalarMomentProfiles hν hr).1))
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα z p b c d e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d e) M N
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1)) ⟨⟨⟨0,le_rfl,hT.le⟩,0⟩⟩

theorem hasCIRMovingFluxExpansion_of_operators (n : ℕ) (hs : 2 ≤ n+1) (b c d e : B) (M N : ℝ)
    (pureOp : HasCIRMovingPureOperator hν hr hT α hα n b c d e M)
    (prodOp : HasCIRProductSourceOperator hν hr hT n b c d e N) :
    HasCIRMovingFluxExpansion hν hr hT α hα hδ ha n hs b c d e M N := by
  have lift := liftMovingFluxExpansion hν hr hT α hα hδ ha n hs b c d e M N
  have first := cirMovingObservation_marginal hT α hδ ha hν hr n
  have second := cirMovingObservation_factor hT α hδ ha hν hr n
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp4 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `first)
      (← Lean.Meta.getFVarFromUserName `second)
      (← Lean.Meta.getFVarFromUserName `pureOp)
      (← Lean.Meta.getFVarFromUserName `prodOp)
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
