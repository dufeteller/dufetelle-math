/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarketAlgebraMap

/-! The exact weak Sobolev market domain and its physical embedding. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T

/-- Continuous time paths of weak derivatives up to and including order s+2. -/
abbrev CIRWeakMarket (T : ℝ) (s : ℕ) := C(Icc (0 : ℝ) T,(weakMarketSpace (s+1) : Type))

noncomputable def cirWeakMarketValue (u : CIRWeakMarket T s) (tx : Θ × ℝ) : ℝ :=
  weakMarketRepresentative (s+1) 0 (u tx.1) tx.2

/-- Bounded linear inclusion of the stated Sobolev market paths, using only
the continuous representatives through s+1. -/
theorem cirWeakMarket_algebraMap :
    HasCIRMarketAlgebraMap hT hs (@cirWeakMarketValue T s) := by
  have lift := exists_cirMarketAlgebraMap hT hs (W := CIRWeakMarket T s) (weakMarketContinuousJets Θ (s+1))
  have bound := norm_weakMarketContinuousJets_le Θ (s+1)
  have diff := hasDerivAt_weakMarketContinuousJets Θ (s+1)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `bound)
      (← Lean.Meta.getFVarFromUserName `diff)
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
