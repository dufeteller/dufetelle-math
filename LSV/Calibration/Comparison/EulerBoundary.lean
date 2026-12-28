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
# Scalar algebra for the additional Euler resolvent at the boundary
-/

set_option autoImplicit false

namespace LSV.Calibration.Comparison.EulerBoundary

/-- Cleared numerator in the conjugated factor operator. -/
theorem factor_numerator (x p n : ℝ) :
    (x-1)*(x+p)*(x-n) = (x*(x+p-1)-p)*(x-n) := by
  ring

/-- The extra potential after estimating the resolvent has a positive
coefficient for every index strictly larger than the weight power. -/
theorem factor_margin {k p n : ℝ} (hk : 1 < k) (hp : 0 < p) (hn : k < n) :
    (k-1)*(n-k) ≤ (n-k)*(k-p/(p+k-1)) := by
  have hd : 0 < p+k-1 := by linarith
  have hu : p/(p+k-1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  rw [mul_comm (k-1)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- In logarithmic coordinates the mixed shift is only k - 1. -/
theorem mixed_shift (k a b : ℝ) :
    (a + (k-1)*b)^2 - 2*(k-1)*a*b = a^2 + (k-1)^2*b^2 := by
  ring

/-- A sufficiently small excess k - 1 fits inside the factor potential. -/
theorem shift_cost {k n : ℝ} (hk : 1 ≤ k) (hn : 2*k ≤ n+1) :
    (k-1)^2 ≤ (k-1)*(n-k) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hn)]

/-- Absorb the mixed product while keeping a positive part of both
the transformed price and factor energies. -/
theorem mixed_margin {r c : ℝ} (hr : 0 ≤ r) (hu : c ≤ 1)
    (x y : ℝ) :
    (c-r)*(x^2+y^2) ≤ c*x^2+y^2-2*r*x*y := by
  linarith [mul_nonneg hr (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg y)]

end LSV.Calibration.Comparison.EulerBoundary
