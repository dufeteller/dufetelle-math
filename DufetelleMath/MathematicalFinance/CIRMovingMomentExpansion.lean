/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalMoments
import DufetelleMath.MathematicalFinance.CIRMovingObservedExpansion

/-! Analytic scalar ratio and square-root profiles in the original gamma law for a conjugated state. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
variable (hT : 0 < T) (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < d) (ha : ∀ t, d ≤ α t)
local notation "pt" => clampTimeInterval hT.le
local notation "P[" h "," t "]" => cirMovingGammaClass h (hd.le.trans (ha t))
variable (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule
set_option backward.isDefEq.respectTransparency false
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Z[" n "," j "," k "," u "]" => cirEnergyJetCoord hν hr hT.le false (n+1) k j u
local notation "Pair[" j "]" => cirVariableGammaPivotPairing hν hr (j:ℝ) false
local notation "path[" h "]" => cirMovingGammaPath α hd ha h
open BanachLSV

local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "p[" n "]" => cirMovingPairedRead hT hν hr n (path[m₀])
local notation "q[" n "]" => cirMovingPairedRead hT hν hr n (path[m₁])
local notation "K[" n "]" => cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1)))
local notation "L[" n "]" => cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1

private def movingExpansionTest (n : ℕ) (hs : 2 ≤ n+1) :=
  @HasCIRObservedExpansion _ _ (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)

private def movingExpansionAtPaths (n : ℕ) (hs : 2 ≤ n+1) (g f : C(Θ,H)) (K L : ℝ) : Prop :=
  movingExpansionTest hT hν hr n hs
    (cirMovingPairedRead hT hν hr n g) (cirMovingPairedRead hT hν hr n f) K L

def HasCIRMovingMomentExpansion (n : ℕ) (hs : 2 ≤ n+1) : Prop :=
  movingExpansionAtPaths hT hν hr n hs (path[m₀]) (path[m₁]) (K[n]) (L[n])

set_option linter.defProp false in
private noncomputable def cirMovingExpansionLift (n : ℕ) (hs : 2 ≤ n+1) :=
  @cirObservedExpansion_of_traces _ _ (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)

theorem cirMovingMomentExpansion (n : ℕ) (hs : 2 ≤ n+1) :
    HasCIRMovingMomentExpansion hT α hd ha hν hr n hs := by
  have lift := cirMovingExpansionLift hT hν hr n hs
  let marginal := p[n]
  let factor := q[n]
  let K₀ := K[n]
  let K₁ := L[n]
  have hc := completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1)
  have he : Nonempty (Θ × ℝ) := ⟨⟨⟨0,le_rfl,hT.le⟩,0⟩⟩
  have first := cirMovingObservation_marginal hT α hd ha hν hr n
  have second := cirMovingObservation_factor hT α hd ha hν hr n
  -- Apply the scalar algebra theorem with the fixed physical structures.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `marginal),
      (← Lean.Meta.getFVarFromUserName `factor),
      (← Lean.Meta.getFVarFromUserName `K₀),
      (← Lean.Meta.getFVarFromUserName `K₁),
      (← Lean.Meta.getFVarFromUserName `hc),
      (← Lean.Meta.getFVarFromUserName `he),
      (← Lean.Meta.getFVarFromUserName `first),
      (← Lean.Meta.getFVarFromUserName `second)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) args
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.other msg) => throwError "{msg}"
      | .error _ => throwError "Kernel rejected the application"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The verified application has a different result type"
    return proof

end DufetelleMath.MathematicalFinance
