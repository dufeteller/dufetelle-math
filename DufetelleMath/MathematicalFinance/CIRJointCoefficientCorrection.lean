/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointSourceCorrection
import DufetelleMath.MathematicalFinance.CIRJointCorrectionProfile

/-! Analytic normalized perturbation of both horizontal contributions at once. -/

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
local notation "R[" n "]" => @IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n
local notation "H[" n "]" => @IsCIRJointCorrectionProfile T (n+1)
local notation "C[" n "]" => (cirFactorDirections T × D[n] × D[n])
local notation "K" => cirConstantCoefficientJet

/-- The covariance correction consists of the reference profile and a
constant coefficient scaled by the correlation perturbation. -/
def IsCIRJointCoefficientCorrection (n : ℕ) (a : ℝ) (q c : B) (b : ℝ) :=
  @IsSourceCorrectionSum C[n] (D[n] × D[n]) Z[n] X[n] Y[n] δ[n] (R[n] a q c) (R[n] a q (K b)) H[n]

/-- Joint analytic source at every scalar pair and state. -/
def HasCIRJointCoefficientCorrection (n : ℕ) (a : ℝ) (q c : B) (b : ℝ) : Prop :=
  @HasAnalyticSourceCorrection C[n] Z[n] X[n] Y[n] _ _ σ[n] ε[n] δ[n]
    (@IsCIRJointCoefficientCorrection ν rate T hν hr hT ι₀ ι₁ n a q c b)

/-- Here b is the covariance normalization ξ√(a₀ rate/ν), without correlation.
No lower bound on the absolute reference correlation is required. -/
theorem cirPairedEnergyJet_jointCoefficientCorrection (n : ℕ) (hn : 2 ≤ n) (a₀ b : ℝ)
    {q c : B} {U V : ℝ} (hq : IsCIRBoundedPriceJet τ q (n+1) U)
    (hc : IsCIRBoundedPriceJet τ c (n+2) V) :
    HasCIRJointCoefficientCorrection hν hr hT n (cirNormalizedPriceFactor ν rate a₀) q c b := by
  let a := cirNormalizedPriceFactor ν rate a₀
  have ref := cirPairedEnergyJet_jointSourceCorrection hν hr hT n hn a₀ hq hc
  have unit := cirPairedEnergyJet_jointSourceCorrection hν hr hT n hn a₀ hq
    (isCIRBoundedPriceJet_const τ (n+2) b)
  have he := exists_cirJointCorrectionProfile T (n+1)
  have lift := @hasAnalyticSourceCorrection_substitute C[n] (D[n] × D[n]) Z[n] X[n] Y[n]
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance) σ[n] ε[n] δ[n]
    (R[n] a q c) (R[n] a q (K b)) H[n]
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[
      `ref,`unit,`he].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
