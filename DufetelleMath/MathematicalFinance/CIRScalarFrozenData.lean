/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarJetData
import DufetelleMath.MathematicalFinance.CIRMeasurableScalarSlices
import DufetelleMath.MathematicalFinance.CIRScalarFieldMaps

/-! The physical pair of scalar jets provides the three frozen fields. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

local notation "Z" => (ℝ × ℝ)

def HasCIRScalarFrozenData {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Z) (f g : E → I × ℝ → ℝ) (C : ℝ) (θ : ℝ → I) : Prop :=
  IsCIRFrozenJetData μ (fun x : E × E => fun r => f x.1 (θ r.1,r.2.1))
    (fun x => fun r => g x.1 (θ r.1,r.2.1)) (fun x => fun r => f x.2 (θ r.1,r.2.1)) C

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "f₀" => (fun (z : U) (r : Θ × ℝ) => scalarPriceRepresentative hT hs z r.1 r.2)
local notation "f₁" => (fun (z : U) (r : Θ × ℝ) => deriv (scalarPriceRepresentative hT hs z r.1) r.2)

/-- This uses the original uniform jet norm. A measurable selection of
dates can be used on each interval of a finite marking schedule. -/
theorem cirScalarFrozenData (μ : Measure Z) {θ : ℝ → Θ} (hθ : Measurable θ) :
    @HasCIRScalarFrozenData U Θ XG XN μ f₀ f₁ K θ := by
  have hK : 0 ≤ K := by positivity
  have lift := @isCIRFrozenJetData_of_scalar U XG XN Θ _ μ f₀ f₁ K hK
  have hm := measurable_scalarPriceRepresentative hT hs
  have hd := measurable_deriv_scalarPriceRepresentative hT hs
  have hb := scalarPriceRepresentative_value_deriv_le hT hs
  have ha := exists_cirScalarFieldMaps hT hs μ
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp6 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `hm)
      (← Lean.Meta.getFVarFromUserName `hd)
      (← Lean.Meta.getFVarFromUserName `hb)
      (← Lean.Meta.getFVarFromUserName `ha)
      (← Lean.Meta.getFVarFromUserName `θ)
      (← Lean.Meta.getFVarFromUserName `hθ)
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
