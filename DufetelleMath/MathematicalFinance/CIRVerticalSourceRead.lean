/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorDirections
import DufetelleMath.MathematicalFinance.CIRSmallVerticalFlux
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetNormed
import DufetelleMath.MathematicalFinance.CIRWeakFluxJetExt
import Foundations.Analysis.AnalyticVerticalFamily

/-! Separating heavy-weight observations for the total source. -/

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

/-- The order-zero pair on the heavy band determines the full source when
read at every center. -/
noncomputable def cirVerticalSourceRead (n : ℕ) (i : ℤ) (U : Y[n]) : W[i] :=
  cirFluxJetCoord (T := T) hν hr true n U.val.2 0 i

/-- Order-zero heavy energy observation in Bochner time. -/
noncomputable def cirVerticalStateRead (n : ℕ) (d : Fin 3) (i : ℤ) (u : X[n]) : P[i] :=
  (A[i,d]).compLpL 2 τ Z[n,i,u]

local notation "R[" n "]" => @cirVerticalSourceRead ν rate T hν hr ι₀ ι₁ n
local notation "L[" n "," d "]" => @cirVerticalStateRead ν rate T hν hr hT ι₀ ι₁ n d

/-- The selected normed structure is the one used by the physical inverse. -/
def IsVerticalSourceReadLinear (n : ℕ) (i : ℤ) : Prop :=
  @IsVerticalReadLinear Y[n] W[i] _ _ δ[n] (R[n] i)

theorem cirVerticalSourceRead_linear (n : ℕ) (i : ℤ) :
    IsVerticalSourceReadLinear (T := T) hν hr n i := by
  have actual := @isLinearMap_cirPairedFluxJetHeavy ν rate T hν hr ι₀ ι₁ n i
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `actual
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

theorem cirVerticalSourceRead_ext (n : ℕ) (U W : Y[n])
    (h : ∀ i, R[n] i U = R[n] i W) : U = W :=
  cirPairedFluxJet_ext_heavy_zero (T := T) hν hr n (u := U) (v := W) h

end DufetelleMath.MathematicalFinance
