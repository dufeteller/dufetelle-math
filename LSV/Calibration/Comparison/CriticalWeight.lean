/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Critical weights for direct unbounded comparison
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.CriticalWeight

/-- With F = U_x + U, the exponential price weight cancels the zeroth order term. -/
theorem price_test (x u flux : ℝ) :
    -(x * flux) - u * flux = -(x + u) * flux := by ring

/-- Substitute U = y Z in the weighted weak diffusion product.
The drift is b and the radial variance is g times y. -/
theorem factor_test {y : ℝ} (hy : 0 < y) (z p g b : ℝ) :
    -(g*y) * (z+y*p) * (p/y-z/y^2) - 2*b*(z+y*p)*(z/y) =
      -(g*y)*p^2 + (g-2*b)*z^2/y - 2*b*z*p := by
  field_simp
  ring

/-- Coefficient at the singular endpoint after drift integration. -/
theorem inward_reserve {g m c y : ℝ} (hy : 0 < y) (hm : g + c ≤ 2*m)
    (z : ℝ) : (g-2*m)*z^2/y ≤ -(c*z^2/y) := by
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg z)]) hy.le

/-- The linear step has an additional square of the total mass.
In log coordinates f = j + j' and the normalized price flux is j'. -/
theorem linear_log_pair (j p : ℝ) :
    (j+p)*p = p^2 + (2*j*p)/2 := by ring

/-- Local integrability of a nonnegative flux pairing is enough
for the zero-trace comparison. -/
theorem drop_price {energy cost price rhs : ℝ} (hp : 0 ≤ price)
    (h : energy + cost + price ≤ rhs) : energy + cost ≤ rhs := by
  linarith

end LSV.Calibration.Comparison.CriticalWeight
