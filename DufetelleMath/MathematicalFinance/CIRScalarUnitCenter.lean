/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra
import DufetelleMath.MathematicalFinance.CIRStationaryCenterPureSource

/-! The unit in the scalar algebra realizes the physical center. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set
namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} (hT : 0 < T)

/-- The unit of the time algebra in the underlying scalar jet space. -/
noncomputable def cirScalarAlgebraUnit (n : ℕ) (hs : 2 ≤ n+1) : cirScalarBochnerJetDomain hT.le (n+1) :=
  @DufetelleMath.Analysis.PointwiseBanachAlgebraData.one
    (cirScalarBochnerJetDomain hT.le (n+1)) ((Icc (0 : ℝ) T) × ℝ)
    (cirScalarMomentStructure hT n).1 (cirScalarMomentStructure hT n).2
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs)

/-- The algebra unit has constant physical trace one at each band. -/
theorem cirScalarPriceTimeAlgebra_one_center (n : ℕ) (hs : 2 ≤ n+1) :
    IsCIRScalarCenter hT.le (n+1) (cirScalarAlgebraUnit hT n hs) := by
  have raw := (exists_cirUniformScalarPriceTimeSpace_constant hT.le (n+1) 1).choose_spec.2
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `raw
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error _ => throwError "Invalid unit trace"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The algebra unit has a different physical trace"
    return proof

end DufetelleMath.MathematicalFinance
