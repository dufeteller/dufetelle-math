/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftWeight

/-! Cancellation of the localization score under change of price center. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The extra horizontal derivative of the center density ratio changes
exactly the test score, so the weak current represents the same physical
price divergence at either center. -/
theorem cirChangeCenter_testDerivative (j k x q v w : ℝ) :
    let R := cirPriceShiftWeight j (k-j)
    let Lj := q-cirPriceBandScore j x
    let Lk := q-cirPriceBandScore k x
    R x*w+deriv R x*v-Lj*(R x*v) = R x*(w-Lk*v) := by
  intro R Lj Lk
  have hScore : cirPriceBandScore j (x-(k-j)) = cirPriceBandScore k x := by
    simp only [cirPriceBandScore]
    rw [show x-(k-j)-j = x-k by ring]
  have he : deriv R x = R x*(cirPriceBandScore k x-cirPriceBandScore j x) := by
    change deriv (cirPriceShiftWeight j (k-j)) x = _
    rw [(hasDerivAt_cirPriceShiftWeight j (k-j) x).deriv,hScore]
  rw [he]
  change R x*w+(R x*(cirPriceBandScore k x-cirPriceBandScore j x))*v-
    (q-cirPriceBandScore j x)*(R x*v) = R x*(w-(q-cirPriceBandScore k x)*v)
  ring

end DufetelleMath.MathematicalFinance
