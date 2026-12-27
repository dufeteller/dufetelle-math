/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingMass

/-!
# Interpolation on a crossing set with a gain in the finer radius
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

namespace Orders
variable (R : Orders ν b) {I : ℝ}


def crossCost := (1+cost ν)*(R.mark+1)
def exponent := 1-1/b-2/(R.k:ℝ)

theorem crossCost_one : 1 ≤ R.crossCost := one_le_mul_of_one_le_of_one_le
  (le_add_of_nonneg_right (cost_pos R.index).le) (le_add_of_nonneg_left R.mark_pos.le)

theorem exponent_lt : R.exponent < 1 := by
  have := one_div_pos.mpr R.b_pos
  have := div_pos two_pos R.k_pos
  unfold exponent
  linarith

theorem cross_scale (hN : 1 ≤ N) (hr : 0 < r) (hE : 1 ≤ E)
    (hc : 1 ≤ R.crossCost*r*N*E) :
    14*(r^R.α)^(1-1/b)*(R.crossCost*r*N)^(1/b)*E^levy b R.k / r ≤
      14*R.crossCost*r^surplus b R.α R.k*N^R.exponent*E := by
  have he := one_pos.trans_le hE
  have hn := one_pos.trans_le hN
  have ha := one_pos.trans_le R.crossCost_one
  have hu : 1 ≤ (R.crossCost*r*N*E)^(1-levy b R.k) :=
    one_le_rpow hc (sub_nonneg.mpr R.room.le)
  rw [div_le_iff₀ hr]
  refine (le_mul_of_one_le_right (by positivity) hu).trans ?_
  have hh : (1/b)+(1-levy b R.k) = R.exponent := by unfold levy exponent; ring
  have hv : ∀ z > (0:ℝ), z^(1/b)*z^(1-levy b R.k) = z^R.exponent := by
    intro z hz
    rw [← rpow_add hz,hh]
  have hw : r^(R.α*(1-1/b))*r^R.exponent = r^surplus b R.α R.k*r := by
    rw [← rpow_add hr,← rpow_add_one hr.ne']
    congr 1
    unfold surplus exponent
    ring
  have ht : E^levy b R.k*E^(1-levy b R.k) = E := by rw [← rpow_add he,add_sub_cancel,rpow_one]
  rw [← rpow_mul hr.le,mul_rpow (by positivity) he.le,
    mul_rpow (by positivity) hn.le,mul_rpow ha.le hr.le,
    mul_rpow (by positivity) hn.le,mul_rpow ha.le hr.le]
  calc
    _ = 14*(R.crossCost^(1/b)*R.crossCost^(1-levy b R.k))*
        (r^(R.α*(1-1/b))*(r^(1/b)*r^(1-levy b R.k)))*
        (N^(1/b)*N^(1-levy b R.k))*(E^levy b R.k*E^(1-levy b R.k)) := by ring
    _ ≤ _ := by
      rw [hv _ ha,hv _ hr,hv _ hn,hw,ht]
      have h := rpow_le_rpow_of_exponent_le R.crossCost_one R.exponent_lt.le
      rw [rpow_one] at h
      convert mul_le_mul_of_nonneg_right h
        (show 0 ≤ 14*r^surplus b R.α R.k*N^R.exponent*E*r by positivity) using 1 <;> ring

theorem local_cost (hI : 0 ≤ I) (hn : 1 ≤ N) (hr : 0 < r) (he : 1 ≤ E)
    (hh : 1 ≤ R.mark*r*I) (hi : 1+I ≤ N*E) :
    1 ≤ R.crossCost*r*N*E ∧ cost ν*(1+r*I) ≤ R.crossCost*r*N*E := by
  have hp := R.mark_pos
  have hc := cost_pos R.index
  have ha : 1+r*I ≤ (R.mark+1)*r*(N*E) := by
    nlinarith only [hh,mul_le_mul_of_nonneg_left (show I ≤ N*E by linarith)
      (show 0 ≤ (R.mark+1)*r by positivity)]
  have he' : 0 ≤ (R.mark+1)*r*(N*E) := by
    have := one_pos.trans_le hn
    have := one_pos.trans_le he
    positivity
  unfold crossCost
  constructor <;> nlinarith only [ha,mul_nonneg hc.le he',mul_nonneg hr.le hI,
    mul_le_mul_of_nonneg_left ha hc.le]

end Orders

end Truncated
end
end LSV.Calibration.CIR
