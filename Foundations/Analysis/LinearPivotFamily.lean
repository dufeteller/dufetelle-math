/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AffinePivotFamily

/-! Bounded linear families of measurable spatial forms on the time pivot. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] {T : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "B" => (U →L[ℝ] F)

private theorem continuous_realization {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : E → Z → Prop) (d : E →ₗ[ℝ] Z) {C : ℝ} (hn : ∀ x, ‖d x‖ ≤ C*‖x‖)
    (hd : ∀ x, P x (d x)) :
    ∃ L : E →L[ℝ] Z, ∀ x, ‖L x‖ ≤ C*‖x‖ ∧ P x (L x) :=
  ⟨d.mkContinuous C hn,fun x => ⟨hn x,hd x⟩⟩

/-- A time-indexed family of linear maps on the parameter gives a single
bounded operator with the same bound. Scalar measurability suffices.
The exceptional time set can depend on the parameter. -/
theorem exists_linear_pivotAction (G : ℝ → E →L[ℝ] V →L[ℝ] Y)
    (hm : ∀ x u v, Measurable (fun t => G t x u v)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ∀ᵐ t ∂τ, ‖G t x‖ ≤ C*‖x‖) :
    ∃ L : E →L[ℝ] B, ∀ x, ‖L x‖ ≤ C*‖x‖ ∧ RepresentsPivotAction (L x) (fun t => G t x) := by
  choose X hX using fun x => exists_pivotAction_of_measurable (fun t => G t x) (hm x) (hb x)
  let d : E →ₗ[ℝ] B :=
    { toFun := X
      map_add' := fun x y => (hX (x+y)).unique (((hX x).add (hX y)).congr
        (Eventually.of_forall fun t => (map_add (G t) x y).symm))
      map_smul' := fun r x => (hX (r • x)).unique (((hX x).smul r).congr
        (Eventually.of_forall fun t => (map_smul (G t) r x).symm)) }
  have hn (x : E) : ‖d x‖ ≤ C*‖x‖ :=
    (hX x).norm_le (mul_nonneg hC (norm_nonneg _)) (hb x)
  have lift := @continuous_realization E _ _ B _ _
  let P := fun (x : E) (L : B) => RepresentsPivotAction L (fun t => G t x)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`P,`d,`C,`hn,`hX].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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

end DufetelleMath.Analysis
