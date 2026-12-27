/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedSignedWitnesses
import DufetelleMath.MathematicalFinance.CIRSmallIncrementPhysical

/-! Classical full profiles of the joint perturbation at every date. -/

open Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem eval_full {Z Ω : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : PointwiseBanachAlgebraData Z Ω) (w : Z) (x : Ω) :
    D.eval (D.one + w) x = 1 + D.eval w x := by
  rw [map_add,D.eval_one]
  rfl

private theorem full_bound (f g w p : ℝ → ℝ) (x : ℝ)
    (hf : f = fun x => 1 + w x) (hg : g = fun x => 1 + p x)
    (h : |w x| ≤ 1 ∧ |deriv w x| ≤ 1 ∧ |p x| ≤ 1 ∧ |deriv p x| ≤ 1) :
    |f x| ≤ 2 ∧ |deriv f x| ≤ 2 ∧ |g x| ≤ 2 ∧ |deriv g x| ≤ 2 := by
  rw [hf,hg,deriv_const_add,deriv_const_add]
  have add {a : ℝ} (ha : |a| ≤ 1) : |1+a| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [ha])
  exact ⟨add h.1,h.2.1.trans one_le_two,add h.2.2.1,h.2.2.2.trans one_le_two⟩

variable {T : ℝ} (hT : 0 < T) (n : ℕ) (hs : 2 ≤ n+1)

local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Θ" => Icc (0 : ℝ) T
local notation "G" => cirScalarMomentStructure hT n
local notation "F[" z "," t "]" => scalarPriceRepresentative hT.le hs z t
local notation "P[" z "," t "]" => F[cirFullScalarProfile hT n hs z,t]

def IsCIRFullScalarValue (w : Z) (t : Θ) : Prop :=
  (P[w,t] : ℝ → ℝ) = fun x => 1 + F[w,t] x

theorem scalarPriceRepresentative_full (w : Z) (t : Θ) :
    IsCIRFullScalarValue hT n hs w t := by
  unfold IsCIRFullScalarValue
  funext x
  have lift := @eval_full Z (Θ × ℝ) G.1 G.2 (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) w (t,x)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `lift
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

def IsCIRFullScalarBound (w p : Z) (t : Θ) (x : ℝ) : Prop :=
  |P[w,t] x| ≤ 2 ∧ |deriv (P[w,t]) x| ≤ 2 ∧
  |P[p,t] x| ≤ 2 ∧ |deriv (P[p,t]) x| ≤ 2

/-- A unit tolerance on the increments controls all four full-profile coefficients. -/
theorem cirFullScalarProfile_bounds (w p : Z)
    (hwp : IsCIRIncrementBound hT n w p (cirIncrementJetTolerance 1)) (t : Θ) (x : ℝ) :
    IsCIRFullScalarBound hT n hs w p t x := by
  exact full_bound (P[w,t]) (P[p,t]) (F[w,t]) (F[p,t]) x
    (scalarPriceRepresentative_full hT n hs w t)
    (scalarPriceRepresentative_full hT n hs p t)
    (scalarPriceRepresentative_pair_of_tolerance hT.le hs w p (ε := 1) hwp t x)

end DufetelleMath.MathematicalFinance
