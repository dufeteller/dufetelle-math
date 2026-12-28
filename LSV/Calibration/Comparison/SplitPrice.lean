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
# Scalar estimates for splitting the two price primitives
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.SplitPrice

/-- Each resolvent pays the same principal pairing. The zeroth order
error of the first one vanishes. -/
theorem split_identity (w F J u v r s l : ℝ) :
    (-(F-u+u)*J + (1-1)*u*(J-r)) +
      (w-1)*(-(F-l*v+v)*J+(1-l)*v*(J-l*s)) =
      -w*F*J + (w-1)*l*(l-1)*v*s := by ring

/-- Pointwise dual estimate for the sum of the two adjoints. -/
theorem adjoint_square {a b w : ℝ} (hw : 0 ≤ w) :
    (a + w*b)^2 ≤ (1+w)*(a^2 + w*b^2) := by
  linarith [mul_nonneg hw (sq_nonneg (a-b))]

/-- Estimate for the actual shifted dual weight. -/
theorem dual_shift {a b w e : ℝ} (hw : 0 ≤ w) (he : 0 < e) :
    (a+b)^2 / (1+w) ≤ (1+e)*(a^2 + b^2/(w+e)) := by
  have hp : 0 < w+e := by positivity
  have hq : 0 < 1+w := by positivity
  field_simp
  linarith [sq_nonneg ((w+e)*a-b),
    mul_nonneg (mul_nonneg he.le hw)
      (add_nonneg (mul_nonneg hp.le (sq_nonneg a)) (sq_nonneg b))]

/-- Add a small constant to the second weight only for the contraction
estimate. No extra price-flux term is introduced. -/
theorem shifted_cost {X Y Z D e : ℝ} (he : 0 ≤ e)
    (hx : X ≤ D + e*Z) (hz : Z ≤ 4*Y) (hy : Y ≤ D) :
    X ≤ (1+4*e)*D := by
  linarith [mul_le_mul_of_nonneg_left hz he, mul_le_mul_of_nonneg_left hy he]

/-- The gap survives the extra contraction loss. -/
theorem choose_loss {k : ℝ} (hk : k^2 < 1) :
    ∃ e : ℝ, 0 < e ∧ k^2*(1+4*e) < 1 := by
  refine ⟨(1-k^2)/4, by linarith, ?_⟩
  linarith [sq_pos_of_ne_zero (show 1-k^2 ≠ 0 by linarith)]

/-- The small-mean side is paid for by the bounded inverse of the
Euler transform. Here N is the flux cost, M the positive mean, A the
annulus lower bound and X the transformed price cost. -/
theorem annulus_cost {M N A X C : ℝ} (hm : 0 < M) (hc : 0 ≤ C)
    (hn : M*N ≤ C*A) (ha : A ≤ M*X) : N ≤ C*X := by
  apply le_of_mul_le_mul_left _ hm
  linarith [mul_le_mul_of_nonneg_left ha hc]

end LSV.Calibration.Comparison.SplitPrice
