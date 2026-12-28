/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedExpansionTraces
import DufetelleMath.MathematicalFinance.CIRPairedMarkedMoment

/-! The analytic calibration quotient for the joint physical variance perturbation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V[" n "," j "," t "," k "," u "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) k j (u).val.1).val.1 t

local notation "D[" n "]" => cirJointVarianceDirections T (n+1)
local notation "R[" t "]" =>
  max 1 (Real.sqrt t)*Real.sqrt ((cirEnergyMeasure ν rate 0 false).real univ)

local notation "P[" n "]" =>
  cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "Q[" n "]" =>
  cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "K[" n "]" => cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1)))
local notation "J[" n "]" => cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1

/-- Simultaneous physical realization of the three moments, with the analytic
quotient and square root, their derivatives, and two-point remainder bounds. -/
def HasCIRPhysicalMarkedExpansion (n : ℕ) (hs : 2 ≤ n+1) (T₀ : ℝ) : Prop :=
  HasCIRMarkedExpansionTraces (X := X[n]) (Y := Y[n]) (Z := D[n]) (Ω := Θ × ℝ)
    (κ := Fin (n+1+1)) ν rate T N[n] (cirScalarMomentStructure hT n)
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) 0 (cirScalarMomentRead hT n)
    P[n] Q[n] (fun j t (u : X[n]) => V[n,j,t,0,u]) cirJointVarianceValue
    K[n] J[n] (cirMarkedMomentBudget ν (n+1)) R[T₀]

set_option linter.defProp false in
private noncomputable def liftMarkedExpansion (n : ℕ) (hs : 2 ≤ n+1) (T₀ : ℝ) :=
  @hasCIRMarkedExpansionTraces X[n] Y[n] D[n] (Θ × ℝ) (Fin (n+1+1)) _ _
    ν rate T N[n] (cirScalarMomentStructure hT n)
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) 0 (cirScalarMomentRead hT n)
    P[n] Q[n] (fun j t (u : X[n]) => V[n,j,t,0,u]) cirJointVarianceValue
    K[n] J[n] (cirMarkedMomentBudget ν (n+1)) R[T₀]
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1)) ⟨⟨⟨0,le_rfl,hT.le⟩,0⟩⟩

/-- In the physical scalar algebra the first-order term is
h + πu − π(mu) − π(m eᵥ). The mixed term π(m eᵥ u) contributes to the remainder.
All three input factors are positive on the same neighborhood. -/
theorem cirPairedEnergyJet_markedExpansion (n : ℕ) (hs : 2 ≤ n+1) {T₀ : ℝ} (hle : T ≤ T₀) :
    HasCIRPhysicalMarkedExpansion hν hr hT n hs T₀ := by
  have lift := liftMarkedExpansion hν hr hT n hs T₀
  have first := cirPairedEnergyJet_marginalMoment hν hr hT n
  have second := cirPairedEnergyJet_factorMoment hν hr hT n
  have marked := cirPairedEnergyJet_markedMoment hν hr hT n hle
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp3 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `first)
      (← Lean.Meta.getFVarFromUserName `second)
      (← Lean.Meta.getFVarFromUserName `marked)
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
