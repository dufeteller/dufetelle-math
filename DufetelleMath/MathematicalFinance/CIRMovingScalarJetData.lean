/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarData
import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation
import DufetelleMath.MathematicalFinance.CIRScalarFrozenData

/-! Physical scalar jet representatives for the moving linear family. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "ev" => (fun (z : U) (v : Θ × ℝ) => scalarPriceRepresentative hT hs z v.1 v.2)

attribute [local instance] scalarUniformGroup scalarUniformNormedSpace

/-- The price evaluation and its spatial derivative obey the time
continuity and uniform norm bounds of the moving homogeneous form. -/
def HasCIRMovingScalarJets : Prop := @IsCIRMovingScalarData U XG XN T ev K

theorem cirMovingScalarData : HasCIRMovingScalarJets hT hs := by
  have lift := @IsCIRMovingScalarData.mk U XG XN T ev K
  have hn : 0 ≤ K := by positivity
  have hl : ∀ (t : Θ) (x : ℝ), ∃ l : U →L[ℝ] ℝ, ∀ z, l z = ev z (t,x) :=
    fun t x => ⟨scalarPriceEvalAt hT hs (t,x),fun _ => rfl⟩
  have hc := contDiff_scalarPriceRepresentative hT hs
  have hp := fun z => (exists_cirUniformScalarPriceTimeSpace_multiplier hT s z ⟨0,by omega⟩).choose_spec.2.1
  have hb := scalarPriceRepresentative_value_deriv_le hT hs
  have hd : ∀ (z : U) (x : ℝ), Continuous (fun t => deriv (scalarPriceRepresentative hT hs z t) x) := by
    intro z x
    have he : (fun t : Θ => deriv (scalarPriceRepresentative hT hs z t) x) =
        fun t => scalarPriceDerivativeRepresentative hT hs z t x :=
      funext fun t => congrFun (deriv_scalarPriceRepresentative hT hs z t) x
    exact (congrArg Continuous he).mpr
      ((exists_cirUniformScalarPriceTimeSpace_multiplier hT s z ⟨1,hs⟩).choose_spec.2.1 x)
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `hn),
      (← Lean.Meta.getFVarFromUserName `hl),
      (← Lean.Meta.getFVarFromUserName `hc),
      (← Lean.Meta.getFVarFromUserName `hp),
      (← Lean.Meta.getFVarFromUserName `hd),
      (← Lean.Meta.getFVarFromUserName `hb)]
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
