/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedMarkedBranch
import DufetelleMath.MathematicalFinance.CIRPairedMomentTraces
import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra

/-! Scalar algebra evaluations for the marked interval action. -/

open MeasureTheory Set
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} (hT : 0 < T)

/-- Evaluate the physical jet pair through the same linear evaluation
that defines the scalar algebra of market and moment observations. -/
theorem cirScalarAlgebra_frozenData (n : ℕ) (hs : 2 ≤ n+1) (μ : Measure (ℝ × ℝ)) :
    HasCIRAlgebraFrozenData (I := Icc (0 : ℝ) T) (cirScalarMomentStructure hT n)
      (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) μ := by
  intro θ hθ
  have h := cirScalarFrozenData hT.le hs μ hθ
  exact h

end DufetelleMath.MathematicalFinance
