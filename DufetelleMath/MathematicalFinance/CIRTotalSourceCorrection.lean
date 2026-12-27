/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCombinedSourceCorrection
import DufetelleMath.MathematicalFinance.CIRJointCoefficientCorrection
import DufetelleMath.MathematicalFinance.CIRAnalyticVerticalFlux

/-! All additional normalized physical sources in one analytic correction. -/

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
local notation "G" => (cirFactorDirections T : Type)
local notation "C[" n "]" => (G × D[n] × D[n])
local notation "R[" n "]" => @IsCIRJointCoefficientCorrection ν rate T hν hr hT ι₀ ι₁ n
local notation "V[" n "]" => @IsCIRBoundedVerticalSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "φ[" n "]" => ContinuousLinearMap.fst ℝ G (D[n] × D[n])

/-- The state and scalar pair entering the physical fluxes are common to
all three perturbations. -/
def IsCIRTotalSourceCorrection (n : ℕ) (a : ℝ) (q c : B) (b ξ : ℝ) :=
  @IsCombinedSourceCorrection C[n] G Z[n] X[n] Y[n] _ _ _ _ δ[n] (R[n] a q c b) (V[n] ξ) φ[n]

/-- Joint analyticity at the zero perturbation for every input pair and state. -/
def HasCIRTotalSourceCorrection (n : ℕ) (a : ℝ) (q c : B) (b ξ : ℝ) : Prop :=
  @HasAnalyticSourceCorrection C[n] Z[n] X[n] Y[n] _ _ σ[n] ε[n] δ[n]
    (@IsCIRTotalSourceCorrection ν rate T hν hr hT ι₀ ι₁ n a q c b ξ)

theorem cirPairedEnergyJet_totalSourceCorrection (n : ℕ) (hn : 2 ≤ n) (a₀ ξ : ℝ)
    {q c : B} {U W : ℝ} (hq : IsCIRBoundedPriceJet τ q (n+1) U)
    (hc : IsCIRBoundedPriceJet τ c (n+2) W) :
    HasCIRTotalSourceCorrection hν hr hT n (cirNormalizedPriceFactor ν rate a₀) q c
      (ξ * Real.sqrt (a₀ * rate / ν)) ξ := by
  let a := cirNormalizedPriceFactor ν rate a₀
  let b := ξ * Real.sqrt (a₀ * rate / ν)
  have he := cirPairedEnergyJet_jointCoefficientCorrection hν hr hT n hn a₀ b hq hc
  have hv := cirPairedEnergyJet_analyticVerticalFlux hν hr hT.le n ξ
  have hz := cirFactorSquare_zero (T := T) ξ
  have lift := @hasAnalyticSourceCorrection_add_vertical C[n] G Z[n] X[n] Y[n]
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    σ[n] ε[n] δ[n] (R[n] a q c b) (V[n] ξ) φ[n] (cirFactorSquare ξ)
    (cirTotalVerticalFluxConstant ν rate 1) (Real.sqrt T)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`he,`hv,`hz].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
