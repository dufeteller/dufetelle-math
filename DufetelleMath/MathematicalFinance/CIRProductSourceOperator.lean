/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPairedCombination
import DufetelleMath.MathematicalFinance.CIRPairedSourceBudget
import DufetelleMath.MathematicalFinance.CIRScalarPairStateSource
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetNormed
import DufetelleMath.MathematicalFinance.CIRReferenceSources

/-! The physical price and covariance product channels form a bounded bilinear map. -/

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
local notation "N[" n "," z "]" => cirScalarTimeJetNorm (s := n+1) hT.le z
local notation "F[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n
local notation "R[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A[" n "," x "]" => cirPairedEnergyJetNorm hν hr hT.le n x
local notation "L[" n "," x "]" => cirEnergyFibreSeq hν hr hT.le false (n+1) (x).val.1
local notation "H[" n "," x "]" => cirEnergyFibreSeq hν hr hT.le true n (x).val.2
local notation "M[" n "," z "]" => cirScalarBochnerJet hT.le (n+1) z

private def productRelation (n : ℕ) (b c d e : B) (z p : Z[n]) (x : X[n]) (U : J[n]) :=
  R[n] z p x b c d e U

/-- Bilinear realization, including every derivative of both fluxes at both weights. -/
def HasCIRProductSourceOperator (n : ℕ) (b c d e : B) (K : ℝ) : Prop :=
  @HasBoundedScalarPairStateSource Z[n] X[n] J[n] G[n] E[n] D[n] (productRelation hν hr hT n b c d e) K

private theorem adjustBound {Y : Type} (R : Y → Prop) (F : Y → ℝ) (A B₀ : ℝ)
    (h : ∃ U, R U ∧ F U ≤ A) (hab : A ≤ B₀) : ∃ U, R U ∧ F U ≤ B₀ := by
  obtain ⟨U,hu,hU⟩ := h
  exact ⟨U,hu,hU.trans hab⟩

private theorem productSourceEstimate (n : ℕ) (a Q C : ℝ) (b c d e : B)
    (h : ∀ (z p : Z[n]) (x : X[n]),
      HasCIRPairedPhysicalSource hν hr n M[n,z] M[n,p] L[n,x] H[n,x] b c d e
        (cirPairedPhysicalSourceBound ν rate n a Q C N[n,z] N[n,p] A[n,x]))
    (z p : Z[n]) (x : X[n]) : ∃ U : J[n], productRelation hν hr hT n b c d e z p x U ∧
        F[n] U ≤ cirPairedPhysicalSourceBudget ν rate n a Q C * max N[n,z] N[n,p] * A[n,x] := by
  have hraw := @HasCIRPairedPhysicalSource.exists_bounded ν rate T hν hr hT.le ι₀ ι₁ n z p x b c d e
    (cirPairedPhysicalSourceBound ν rate n a Q C N[n,z] N[n,p] A[n,x]) (h z p x)
  have he := @cirPairedPhysicalSourceBound_le ν rate n a Q C N[n,z] N[n,p] A[n,x]
    ((norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT.le (n+1) z 0 0 (Nat.zero_le _)))
    ((norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT.le (n+1) p 0 0 (Nat.zero_le _)))
    (((norm_nonneg _).trans (norm_cirEnergyJetCoord_le hν hr hT.le true n x.val.2 0 0)).trans
      (le_max_right (cirEnergyJetNorm hν hr hT.le false (n+1) x.val.1) _))
  exact @adjustBound J[n] (R[n] z p x b c d e) F[n] _ _ hraw he

/-- Simultaneous bilinear dependence on the multiplier pair and the state. -/
theorem hasCIRProductSourceOperator_of_bound (n : ℕ) (a Q C : ℝ) (b c d e : B)
    (h : ∀ (z p : Z[n]) (x : X[n]),
      HasCIRPairedPhysicalSource hν hr n M[n,z] M[n,p] L[n,x] H[n,x] b c d e
        (cirPairedPhysicalSourceBound ν rate n a Q C N[n,z] N[n,p] A[n,x])) :
    HasCIRProductSourceOperator hν hr hT n b c d e (cirPairedPhysicalSourceBudget ν rate n a Q C) := by
  have lift := @hasBoundedScalarPairStateSource_of_combination Z[n] X[n] J[n] G[n] E[n] D[n] (productRelation hν hr hT n b c d e)
    (cirPairedPhysicalSourceBudget ν rate n a Q C) (cirPairedPhysicalSourceBudget_nonneg ν rate n a Q C)
  have est := productSourceEstimate hν hr hT n a Q C b c d e h
  have left := fun (z p w q : Z[n]) (x : X[n]) (U V W : J[n]) =>
    @IsCIRPairedProductSource.linearCombination_left ν rate T hν hr hT.le ι₀ ι₁ n z p w q x b c d e U V W
  have right := fun (z p : Z[n]) (x y : X[n]) (U V W : J[n]) =>
    @IsCIRPairedProductSource.linearCombination_right ν rate T hν hr hT.le ι₀ ι₁ n z p x y b c d e U V W
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp3 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `est)
      (← Lean.Meta.getFVarFromUserName `left)
      (← Lean.Meta.getFVarFromUserName `right)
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

/-- The coefficient bounds common to all initial intervals suffice to control
the product operator at either reference. -/
theorem HasCIRReferenceSources.bilinearProduct (n : ℕ) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (h : HasCIRReferenceSources hν hr hT.le n a₀ q c Q C) :
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRProductSourceOperator hν hr hT n (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q) (cirPairedPhysicalSourceBudget ν rate n a Q C) :=
  hasCIRProductSourceOperator_of_bound hν hr hT n (cirNormalizedPriceFactor ν rate a₀) Q C
    _ _ _ _ h.1

end DufetelleMath.MathematicalFinance
