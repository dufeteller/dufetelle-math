/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAnalyticPriceFields

/-! Scalar market jets as analytic fields on the joint space. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)
local notation "F" => (boundedMeasurableFields Ω : Type)

variable {s : ℕ}
variable (hT : 0 ≤ T) (hs : 2 ≤ s)
local notation "Space" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "Eval" => scalarPriceRepresentative hT hs
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

def IsCIRScalarFieldInput (w : D → Space) (p : D) : Prop :=
  @AnalyticAt ℝ D Space _ _ _ XG XN w p

def HasCIRScalarAnalyticFields (w : D → Space) (p : D) : Prop :=
    IsAnalyticBoundedField p (fun y (r : Ω) => Eval (w y) r.1 r.2.1) ∧
    IsAnalyticBoundedField p (fun y (r : Ω) => deriv (Eval (w y) r.1) r.2.1)

def HasCIRScalarFieldLift : Prop :=
  ∀ (p : D) (w : D → Space), IsCIRScalarFieldInput hT w p → HasCIRScalarAnalyticFields hT hs w p

include T s hT hs D iG iS in
theorem cirAnalyticScalarFields : HasCIRScalarFieldLift (D := D) hT hs := by
  intro p w hw
  have lift := @cirAnalyticPriceFields_of_eval T D _ _ Space XG XN
  let eval₀ := scalarPriceEval hT hs
  let r := K
  have hr : 0 ≤ r := by unfold r; positivity
  have hc := @contDiff_scalarPriceRepresentative T hT s hs
  have hm := measurable_scalarPriceRepresentative hT hs
  have hd := measurable_deriv_scalarPriceRepresentative hT hs
  have hb := @scalarPriceRepresentative_value_deriv_le T hT s hs
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`eval₀,`r,`hr,`hc,`hm,`hd,`hb,`p,`w,`hw].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
