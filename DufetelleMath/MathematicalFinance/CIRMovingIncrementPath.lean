/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenContinuity
import DufetelleMath.MathematicalFinance.CIRMovingScalarIncrement
import DufetelleMath.MathematicalFinance.CIRSignedWitnesses

/-! Time regularity of the scalar increments feeding the homogeneous evolution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {T ε : ℝ} (hT : 0 < T) {n : ℕ} (hs : 2 ≤ n+1)
local notation "Θ" => Icc (0:ℝ) T
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)

/-- Time continuity of the actual increments and of the spatial slope
read by the frozen form at each fixed price. -/
theorem cirMovingScalar_incrementPath (w y : Z)
    (hi : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε)) :
    HasCIRMovingIncrementPath (cirMovingIncrementAt hT.le hs w y (ε:=ε) hi) := by
  refine ⟨(exists_cirUniformScalarPriceTimeSpace_multiplier hT.le (n+1) w
    ⟨0,by omega⟩).choose_spec.2.1,?_,
    (exists_cirUniformScalarPriceTimeSpace_multiplier hT.le (n+1) y
    ⟨0,by omega⟩).choose_spec.2.1⟩
  intro x
  have he : (fun t : Θ => deriv (scalarPriceRepresentative hT.le hs w t) x) =
      fun t => scalarPriceDerivativeRepresentative hT.le hs w t x := by
    funext t
    exact congrFun (deriv_scalarPriceRepresentative hT.le hs w t) x
  exact (congrArg Continuous he).mpr
    ((exists_cirUniformScalarPriceTimeSpace_multiplier hT.le (n+1) w ⟨1,hs⟩).choose_spec.2.1 x)

end DufetelleMath.MathematicalFinance
