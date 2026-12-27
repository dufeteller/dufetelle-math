/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BinBounds

/-!
# Weighted Lipschitz estimates for a localized logarithmic increment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open Flux (radius radius_pos radius_le)
namespace Bin
variable {x y a b r ν : ℝ} (i : ℕ)


variable {R A : ℝ}

theorem upper (ha : 0 < a) (hb : 0 < b) :
    (log a-log b)*b ≤ a-b := by
  rw [← log_div ha.ne' hb.ne']
  refine (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos ha hb)) hb.le).trans ?_
  rw [sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]

theorem movement (ha : 0 < a) (hb : 0 < b) (hA : 1 ≤ A) (hr : b ≤ A*a) :
    b*|log a - log b| ≤ A*|a-b| := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hb h)),abs_of_nonneg (sub_nonneg.mpr h),mul_comm]
    exact (upper ha hb).trans (le_mul_of_one_le_left (sub_nonneg.mpr h) hA)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (log_le_log ha h)),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr h)]
  refine (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (log_le_log ha h))).trans ?_
  rw [mul_assoc,mul_comm a]
  exact mul_le_mul_of_nonneg_left (upper hb ha) (zero_le_one.trans hA)

theorem localized (hR : 1 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hb : 0 ≤ b) (hh : b*|x-y| ≤ A*|a-b|) :
    |a*f i x - b*f i y| ≤ (1+A)*(3*K*R)*|a-b| := by
  have hk := K_one
  have hp : 0 < 3*K*R := by
    have : 0 < K := by linarith
    have : 0 < R := by linarith
    positivity
  rw [show a*f i x-b*f i y = (a-b)*f i x+b*(f i x-f i y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb]
  calc
    _ ≤ |a-b| *(3*K*R) + b*(3*K*R*|x-y|) := add_le_add
      (mul_le_mul_of_nonneg_left (bounds i hR hx).1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (lip i hR hy hx).1 hb)
    _ = |a-b| *(3*K*R) + (3*K*R)*(b*|x-y|) := by ring
    _ ≤ |a-b| *(3*K*R) + (3*K*R)*(A*|a-b|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hp.le)
    _ = _ := by ring

end Bin
end
end LSV.Calibration.CIR
