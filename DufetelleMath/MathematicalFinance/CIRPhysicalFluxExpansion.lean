/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPureSourceOperator
import DufetelleMath.MathematicalFinance.CIRProductSourceOperator
import DufetelleMath.MathematicalFinance.CIRObservedJointFluxExpansion
import DufetelleMath.MathematicalFinance.CIRPhysicalMomentExpansion

/-! The two physical source channels as an analytic map into the paired flux space. -/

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

/-- The moments and both channels are identified in the physical jets, with
operator bounds, the full derivative, and two estimates on the joint remainder. -/
def HasCIRPhysicalFluxExpansion (n : ℕ) (hs : 2 ≤ n+1) (b c d e : B) (M N : ℝ) : Prop :=
  @HasObservedJointFluxExpansion X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b c d e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d e) M N

set_option linter.defProp false in
private noncomputable def liftPhysicalFluxExpansion (n : ℕ) (hs : 2 ≤ n+1) (b c d e : B) (M N : ℝ) :=
  @hasObservedJointFluxExpansion X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b c d e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d e) M N
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1)) ⟨⟨⟨0,le_rfl,hT.le⟩,0⟩⟩

theorem hasCIRPhysicalFluxExpansion_of_operators (n : ℕ) (hs : 2 ≤ n+1) (b c d e : B) (M N : ℝ)
    (pureOp : HasCIRPureSourceOperator hν hr hT n b c d e M)
    (prodOp : HasCIRProductSourceOperator hν hr hT n b c d e N) :
    HasCIRPhysicalFluxExpansion hν hr hT n hs b c d e M N := by
  have lift := liftPhysicalFluxExpansion hν hr hT n hs b c d e M N
  have first := cirPairedEnergyJet_marginalMoment hν hr hT n
  have second := cirPairedEnergyJet_factorMoment hν hr hT n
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

/-- With either reference, the normalized full price and covariance sources have
a joint expansion in the market perturbation and the paired energy state. -/
theorem HasCIRReferenceSources.physicalFluxExpansion (n : ℕ) (hs : 2 ≤ n+1)
    (a₀ : ℝ) (q c : B) (Q C : ℝ) (h : HasCIRReferenceSources hν hr hT.le n a₀ q c Q C) :
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRPhysicalFluxExpansion hν hr hT n hs (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q) (cirPairedPureSourceBudget hν hr n a Q C)
      (cirPairedPhysicalSourceBudget ν rate n a Q C) :=
  hasCIRPhysicalFluxExpansion_of_operators hν hr hT n hs _ _ _ _ _ _
    (HasCIRReferenceSources.linearPure hν hr hT n a₀ q c Q C h)
    (HasCIRReferenceSources.bilinearProduct hν hr hT n a₀ q c Q C h)

end DufetelleMath.MathematicalFinance
