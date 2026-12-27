/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingEvent

/-!
# Two independent costs of crossing a threshold, before integration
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

open SmoothCut (L U θ C)
variable {i j n l : ℕ}

namespace Orders
variable (R : Orders ν b) {Q : Profile ν}


def mark := 36/(ν^2 * radius R.gap)
def windowSize := 3/radius R.gap

theorem mark_pos : 0 < R.mark := by
  have := radius_pos R.gap
  have := R.index
  unfold mark
  positivity

theorem windowSize_pos : 0 < R.windowSize := div_pos (by norm_num) (radius_pos _)

theorem radius_eq (h : R.Cross n j (L Q)) :
    radius j = radius (j-R.gap)*radius R.gap := by
  have := R.height_test h
  rw [← multiply,Nat.sub_add_cancel (by omega)]

theorem crossing_mass (h : R.Cross n j (L Q)) :
    1 ≤ R.mark * radius j * Q.I ∧ 1 ≤ 2*U Q (j-R.gap) := by
  obtain ⟨hl,_,hh⟩ := R.comparison h
  have hu := (SmoothCut.L_close Q (j-R.gap)).2
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show j-R.gap ≠ 0 from (Nat.zero_le n |>.trans_lt hl).ne')
  change j-R.gap = k+1 at hk
  have ht := weighted Q (radius_pos (k+1))
  rw [← SmoothCut.L_next,← hk] at ht
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => Q.cost_nonneg hy))
  have hr := radius_pos (j-R.gap)
  have hn := R.index
  have he : ν^2 ≤ 36*radius (j-R.gap)*Q.I := by
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ 1-L Q (j-R.gap) by linarith) 2)
        (sq_nonneg ν)
    nlinarith only [ha,ht,mul_le_of_le_one_left (mul_nonneg hr.le hi)
      (show L Q (j-R.gap) ≤ 1 by linarith)]
  refine ⟨?_,by linarith⟩
  have hd := radius_pos R.gap
  rw [mark,R.radius_eq h]
  field_simp
  exact he

theorem window_eq (h : R.Cross n j (L Q)) :
    R.windowSize*radius j = 3*radius (j-R.gap) := by
  have := radius_pos R.gap
  rw [windowSize,R.radius_eq h]
  field_simp

end Orders

end Truncated
end
end LSV.Calibration.CIR
