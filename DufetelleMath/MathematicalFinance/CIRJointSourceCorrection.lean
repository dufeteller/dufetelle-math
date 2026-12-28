/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointSourceAction
import DufetelleMath.MathematicalFinance.CIRAnalyticSourceCorrection

/-! Source relation for a single pair of joint price and covariance perturbations. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "D[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "σ[" n "]" => cirScalarMomentStructure hT n
local notation "δ[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "ε[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "K" => cirConstantCoefficientJet
local notation "P[" n "]" => cirPairedPureSourceBudget hν hr n
local notation "L[" n "]" => cirPairedPhysicalSourceBudget ν rate n
local notation "R[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Q[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A[" n "]" => @IsCIRPairedJointFlux ν rate T hν hr hT.le ι₀ ι₁ n

/-- The physical product rule, retaining the underlying pure and product
source observations as well as both two-weight multiplication laws. -/
def IsCIRJointSourceAction (n : ℕ) (a : ℝ) (q c : B) :=
  @IsScalarLeibnizAction (D[n] × D[n]) Z[n] X[n] Y[n] δ[n]
    (fun z p => R[n] z p (K a) (cirPriceSourceValueJet a q) c (cirCovarianceSourceValueJet c q))
    (fun z p => R[n] z p (K 0) (K a) (K 0) c)
    (fun z p x => Q[n] z p x (K a) (cirPriceSourceValueJet a q) c (cirCovarianceSourceValueJet c q))
    (fun z p x => Q[n] z p x (K 0) (K a) (K 0) c)
    (A[n] false) (A[n] true)

local notation "R₀[" n "]" => @IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n

/-- Analytic dependence at the unperturbed coefficient for every
scalar pair and every state. -/
def HasCIRJointSourceCorrection (n : ℕ) (a : ℝ) (q c : B) : Prop :=
  @HasAnalyticSourceCorrection (D[n] × D[n]) Z[n] X[n] Y[n] _ _ σ[n] ε[n] δ[n] (R₀[n] a q c)

theorem cirPairedEnergyJet_jointSourceCorrection (n : ℕ) (hn : 2 ≤ n) (a₀ : ℝ)
    {q c : B} {U V : ℝ} (hq : IsCIRBoundedPriceJet τ q (n+1) U)
    (hc : IsCIRBoundedPriceJet τ c (n+2) V) :
    HasCIRJointSourceCorrection hν hr hT n (cirNormalizedPriceFactor ν rate a₀) q c := by
  let a := cirNormalizedPriceFactor ν rate a₀
  have act := cirPairedEnergyJet_jointSourceAction hν hr hT n hn a₀ hq hc
  have lift := @HasScalarLeibnizAction.correction (D[n] × D[n]) Z[n] X[n] Y[n]
    (by infer_instance) (by infer_instance) σ[n] ε[n] δ[n]
    (fun z p => R[n] z p (K a) (cirPriceSourceValueJet a q) c (cirCovarianceSourceValueJet c q))
    (fun z p => R[n] z p (K 0) (K a) (K 0) c)
    (fun z p x => Q[n] z p x (K a) (cirPriceSourceValueJet a q) c (cirCovarianceSourceValueJet c q))
    (fun z p x => Q[n] z p x (K 0) (K a) (K 0) c)
    (A[n] false) (A[n] true)
    (P[n] a U V + P[n] a 0 V) (L[n] a U V + L[n] a 0 V) (2^(n+2))
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[
      `act].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
