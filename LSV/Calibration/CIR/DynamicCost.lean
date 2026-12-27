/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicScale

/-!
# A separable majorant for the four contributions in (10.15)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

namespace Tuning
variable (S : Tuning p w ξ)


theorem price_term (hr : r ∈ Ioc (0:ℝ) 1) (hb : 1 ≤ B) :
    B^w * (r^S.gain * B^(-(p*S.b))) ≤ S.decay r B := by
  rw [mul_left_comm,← rpow_add (zero_lt_one.trans_le hb)]
  exact S.powers hr hb (by have he : 3*S.η ≤ S.gain := S.frequency
                           linarith [S.small.1]) S.second_moment

theorem cost_upper (hc : 0 < c) (hr : r ∈ Ioc (0:ℝ) 1) (hb : 1 ≤ B) (hn : 0 < N) :
    S.cost (S.resolution c r B) N r B ≤ S.decay r B*S.fee c N := by
  have hp := hr.1
  have hu := zero_lt_one.trans_le hb
  have h₁ := mul_le_mul_of_nonneg_left (S.powers hr hb S.first_gain S.first_moment)
    (rpow_pos_of_pos hc (-1-S.η)).le
  rw [← S.time_term hc hp hu] at h₁
  have h₂ := S.price_term hr hb
  have h₃ : S.resolution c r B ≤ c*S.decay r B := by
    rw [resolution,mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.powers hr hb (by unfold order; linarith)
      (by unfold order; linarith)) hc.le
  rw [cost,S.linear_term hp hu,mul_assoc _ (√N),S.nonlinear_term r hu hn,fee]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (rpow_pos_of_pos hn S.power).le,h₃]

def weight (j i : ℕ) := (1+|log (radius j)|)*S.decay (radius j) (radius i)⁻¹
def row (j : ℕ) := (1+|log (radius j)|)*radius j^S.η
def column (i : ℕ) := radius i^S.η

theorem weight_eq (j i : ℕ) : S.weight j i = S.row j * S.column i := by
  rw [weight,row,column,decay,inv_rpow (radius_pos i).le,rpow_neg (radius_pos i).le,inv_inv,
    mul_assoc]

theorem row_pos (j : ℕ) : 0 < S.row j :=
  mul_pos (by positivity) (rpow_pos_of_pos (radius_pos _) _)
theorem column_pos (i : ℕ) : 0 < S.column i := rpow_pos_of_pos (radius_pos _) _

theorem weights : Summable S.row ∧ Summable S.column := by
  let a := (1/2:ℝ)^S.η
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := rpow_lt_one (by norm_num) (by norm_num) S.small.1
  have hc := summable_geometric_of_lt_one ha.le hb
  have hd : Summable (fun n : ℕ => (n:ℝ)*a^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖a‖ < 1 by rw [Real.norm_of_nonneg ha.le]; exact hb)
  have he (n : ℕ) : radius n ^ S.η = a^n := by
    rw [radius,← rpow_natCast_mul (by norm_num),mul_comm (n:ℝ) S.η,rpow_mul_natCast (by norm_num)]
  refine ⟨(hc.add (hd.mul_right |log (1/2)|)).congr ?_,hc.congr fun n => (he n).symm⟩
  intro n
  rw [row,he,radius,log_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  ring

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
