/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalBoundedRead
import DufetelleMath.MathematicalFinance.CIRVerticalStateRead

/-! Joint analytic dependence of the vertical factor source on both physical weights. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) true
local notation "H[" i "]" => (Lp ℝ 2 μ[i] : Type)
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "P[" i "]" => (Lp H[i] 2 τ : Type)
local notation "W[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "A[" i "," d "]" => @cirClosedEnergyGraph_component ν rate μ[i] (ι₁ i) d
local notation "D" => cirFactorDirections T
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "σ[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT ι₀ ι₁ n
local notation "δ[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "Z[" n "," i "," u "]" => (cirEnergyJetCoord hν hr hT true n 0 i (u).val.2).val.2
local notation "K[" ξ "," ε "]" => cirFactorCurrentBound ν rate ξ ε
local notation "M[" ξ "," p "]" =>
  cirVerticalCurrentValue ν rate hT ξ (cirFactorDirectionE p) (cirFactorDirectionB p)

local notation "R[" n "]" => @cirVerticalSourceRead ν rate T hν hr ι₀ ι₁ n
local notation "L[" n "," d "]" => @cirVerticalStateRead ν rate T hν hr hT ι₀ ι₁ n d
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "S[" n "," ξ "]" => IsCIRVerticalSource hν hr hT n ξ
local notation "a" => cirFactorStateMultiplier hT ν rate
local notation "b" => cirFactorGradientMultiplier hT
local notation "C₀" => cirTotalVerticalFluxConstant ν rate 1

/-- Analytic dependence on drift, volatility and the two-weight state,
with an order-independent linear bound proportional to √T for the pure
factor contribution and a uniform bound for the bilinear interaction. -/
theorem cirPairedEnergyJet_analyticVerticalFlux (n : ℕ) (ξ : ℝ) :
    HasCIRAnalyticVerticalFlux hν hr hT n ξ := by
  have lift := @hasAnalyticVerticalFamily_of_reads (ℝ × ℝ) ℤ D X[n] Y[n] _
    (fun i : ℤ => μ[i]) τ (by infer_instance) (by infer_instance)
  let state := σ[n]
  let source := δ[n]
  let φ := cirFactorSquare (T := T) ξ
  let ψ := cirFactorSquare (T := T) 1
  have hφ := cirFactorSquare_analyticAt (T := T) ξ
  have hψ := cirFactorSquare_odd (T := T)
  let obs := R[n]
  have hp := cirVerticalSourceRead_linear (T := T) hν hr n
  have he := cirVerticalSourceRead_ext (T := T) hν hr n
  let α := a
  let β := b
  have ha := cirFactorStateMultiplier_linear hT ν rate
  have hb := cirFactorGradientMultiplier_linear hT
  let u := L[n,0]
  let v := L[n,2]
  have hu := cirVerticalStateRead_linear hν hr hT n 0
  have hv := cirVerticalStateRead_linear hν hr hT n 2
  let C := C₀
  let R₀ := Real.sqrt T
  have hC := cirTotalVerticalFluxConstant_nonneg hν hr 1
  have hR := Real.sqrt_nonneg T
  let Q := IsCIRBoundedVerticalSource hν hr hT n ξ
  have small := exists_cirVerticalUnitRead hν hr hT n
  have full := exists_cirVerticalFullRead hν hr hT n ξ
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[
      `state,`source,`φ,`ψ,`hφ,`hψ,`obs,`hp,`he,
      `α,`β,`ha,`hb,`u,`v,`hu,`hv,`C,
      `R₀,`hC,`hR,`Q,`small,`full].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
