/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarJointContinuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Joint measurability of the scalar price trace and its price derivative. -/

open Set

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)

/-- The scalar price trace is jointly measurable on the closed time interval. -/
theorem measurable_scalarPriceRepresentative (z : cirScalarBochnerJetDomain hT s) :
    Measurable (fun p : Icc (0 : ℝ) T × ℝ => scalarPriceRepresentative hT hs z p.1 p.2) :=
  (continuous_scalarPriceRepresentative hT hs z).measurable

/-- Joint continuity of the trace gives joint measurability of its price
derivative, including the two endpoint slices. -/
theorem measurable_deriv_scalarPriceRepresentative (z : cirScalarBochnerJetDomain hT s) :
    Measurable (fun p : Icc (0 : ℝ) T × ℝ => deriv (scalarPriceRepresentative hT hs z p.1) p.2) :=
  measurable_deriv_with_param (f := fun t x => scalarPriceRepresentative hT hs z t x)
    (continuous_scalarPriceRepresentative hT hs z)

end DufetelleMath.MathematicalFinance
