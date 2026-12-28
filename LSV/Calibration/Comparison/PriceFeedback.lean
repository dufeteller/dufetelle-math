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
# Scalar inequalities for price-dependent factor coefficients
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.PriceFeedback

/-- After testing with the exponential price weight, the two extra
local terms cancel and leave a resolvent of the price flux. -/
theorem resolvent_price (f u j r l : ℝ) :
    -(f - l*u + u)*j + (1-l)*u*(j-l*r) =
      -f*j + l*(l-1)*u*r := by ring

/-- The factor commutators cost a small multiple of the dissipation
and a multiple of the first factor moment of the energy. -/
theorem absorb_error {D E H e : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    (hp : 0 ≤ e) (h : H^2 ≤ e^2 * D * E) :
    2*H ≤ e*(D+E) := by
  by_contra! hlt
  have hn : 0 ≤ e*(D+E) := by positivity
  have hu := mul_pos (sub_pos.mpr hlt)
    (add_pos_of_pos_of_nonneg (hn.trans_lt hlt) hn)
  linarith [sq_nonneg (e*(D-E))]

/-- Price absorption on a finite range of levels. -/
theorem finite_range {P A H : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ A)
    (hh : H^2 ≤ P*A) : H ≤ P/4 + A := by
  by_contra! hlt
  have hn : 0 ≤ P/4 + A := by positivity
  have hu := mul_pos (sub_pos.mpr hlt)
    (add_pos_of_pos_of_nonneg (hn.trans_lt hlt) hn)
  linarith [sq_nonneg (P - 4*A)]

/-- Control the possibly nonzero mass at infinity by an annular
estimate and the deviation from that mass. -/
theorem annular_transfer {tail mass energy err ratio : ℝ}
    (hr : 0 ≤ ratio) (ht : tail ≤ 2*ratio*mass + err)
    (hm : mass ≤ 2*energy + err) :
    tail ≤ 4*ratio*energy + (2*ratio+1)*err := by
  linarith [mul_le_mul_of_nonneg_left hm hr]

end LSV.Calibration.Comparison.PriceFeedback
