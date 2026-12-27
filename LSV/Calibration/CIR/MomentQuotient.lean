/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentCut
import LSV.Calibration.CIR.MomentOrders

/-!
# A common pointwise bound for (58) and the spatial crossing estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}

variable {M L W E N Z J A H c : ℝ}


def levy (b p : ℝ) := 2/b+2/p

theorem toll (hp : 0 < p) (hE : 1 ≤ E) (hj : |J|^p ≤ E) :
    1+J^2 ≤ 2*E^(2/p) := by
  have hh := rpow_le_rpow (by positivity) hj (show 0 ≤ 2/p by positivity)
  rw [← rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp.ne',rpow_two,sq_abs] at hh
  linarith [one_le_rpow hE (show 0 ≤ 2/p by positivity)]

theorem quotient (hb : 1 < b) (hL : 0 < L) (hW : 0 < W) (hZ : 0 < Z)
    (ha : r ≤ 1) (ht : 0 < t)
    (he : W ≤ t*L)
    (hm : M ≤ 3*r*W+4*Z^(1/b)*W^(1-1/b)) :
    M/L ≤ 3*t+4*t^(1-1/b)*Z^(1/b)*(L⁻¹)^(1/b) := by
  have hp := one_pos.trans hb
  have hq : 0 ≤ 1-1/b := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  rw [div_le_iff₀ hL]
  refine hm.trans ?_
  rw [add_mul]
  refine add_le_add (by nlinarith [mul_le_of_le_one_left hW.le ha]) ?_
  have hh := rpow_le_rpow hW.le he hq
  rw [mul_rpow ht.le hL.le,rpow_sub hL,rpow_one] at hh
  rw [inv_rpow hL.le]
  exact (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 4*Z^(1/b) by positivity)).trans_eq (by ring)

theorem normalized (hb : 1 < b) (hp : 0 < p)
    (hL : 0 < L) (hW : 0 < W) (hZ : 0 < Z) (hM : 0 ≤ M)
    (ha : r ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (he : W ≤ t*L) (hm : M ≤ 3*r*W+4*Z^(1/b)*W^(1-1/b))
    (hE : 1 ≤ E) (hA : 0 < A) (hv : 1 ≤ A*E)
    (hi : L⁻¹ ≤ A*E) (hz : Z ≤ E) (hj : |J|^p ≤ E) :
    (1+J^2)*M/L ≤ 14*t^(1-1/b)*A^(1/b)*E^levy b p := by
  have h := quotient hb hL hW hZ ha ht he hm
  have h₀ := one_pos.trans_le hE
  have h₁ := one_div_pos.mpr (one_pos.trans hb)
  have h₂ : t ≤ t^(1-1/b) := by
    simpa using rpow_le_rpow_of_exponent_ge ht ht' (show 1-1/b ≤ 1 by linarith)
  have h₃ : t ≤ t^(1-1/b)*E^(1/b)*(A*E)^(1/b) :=
    (h₂.trans (le_mul_of_one_le_right (by positivity) (one_le_rpow hE h₁.le))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hv h₁.le))
  have h₄ : Z^(1/b)*(L⁻¹)^(1/b) ≤ E^(1/b)*(A*E)^(1/b) :=
    mul_le_mul (rpow_le_rpow hZ.le hz h₁.le) (rpow_le_rpow (by positivity) hi h₁.le)
      (by positivity) (by positivity)
  have hu : M/L ≤ 7*t^(1-1/b)*E^(1/b)*(A*E)^(1/b) := by
    linarith only [h,h₃,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ t^(1-1/b))]
  rw [mul_div_assoc]
  refine (mul_le_mul (toll hp hE hj) hu (div_nonneg hM hL.le) (by positivity)).trans_eq ?_
  rw [mul_rpow hA.le h₀.le,levy,show 2/b+2/p = (1/b+1/b)+2/p by ring,
    rpow_add h₀,rpow_add h₀]
  ring

end Truncated
end
end LSV.Calibration.CIR
