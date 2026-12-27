/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxYoung

/-!
# Summable dyadic costs for fluxes satisfying (6.3)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Flux
variable {p r s ε E D X H J B a : ℝ}


def radius (n : ℕ) : ℝ := (1/2:ℝ)^n
def gain (p s : ℝ) := s - 1/2 - 1/p
def loss (n : ℕ) := 2+4*((n:ℝ)+1)*|log (1/2)|
def fee (p s : ℝ) (n : ℕ) := radius n ^ gain p s * loss n

variable {n j : ℕ}

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem radius_le (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem radius_limit : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem loss_ge (n : ℕ) : 1 ≤ loss n := by
  unfold loss
  exact one_le_two.trans (le_add_of_nonneg_right (by positivity))

theorem fee_pos (p s : ℝ) (n : ℕ) : 0 < fee p s n :=
  mul_pos (rpow_pos_of_pos (radius_pos n) _) (one_pos.trans_le (loss_ge n))

theorem fees (hs : 1/2 + 1/p < s) : Summable (fee p s) := by
  let a := (1/2:ℝ)^gain p s
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by unfold gain; linarith)
  have hc := summable_geometric_of_lt_one ha.le hb
  have hd : Summable (fun n : ℕ => (n:ℝ)*a^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖a‖ < 1 by rw [Real.norm_of_nonneg ha.le]; exact hb)
  refine ((hc.mul_left 2).add (((hd.add hc).mul_left 4).mul_right |log (1/2)|)).congr ?_
  intro n
  unfold fee radius loss
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ) (gain p s),Real.rpow_mul_natCast (by norm_num)]
  unfold a
  ring

theorem nearby (hj : j = n ∨ j = n+1) :
    radius j ≤ radius n ∧ radius n ≤ 2*radius j ∧
    2+4*|log (radius j)| ≤ loss n := by
  have hn := radius_pos n
  have hl : 2+4*|log (radius j)| ≤ loss n := by
    rw [radius,log_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),loss,mul_assoc]
    have hh : (j:ℝ) ≤ n+1 := by exact_mod_cast (show j ≤ n+1 by omega)
    gcongr
  refine ⟨?_,?_,hl⟩ <;> rcases hj with rfl|rfl <;> simp only [radius,pow_succ] at * <;> linarith

theorem derivative_scale (p s : ℝ) (n : ℕ) :
    radius n ^ s = radius n ^ gain p s * (√(radius n) * radius n^(1/p)) := by
  have hr := radius_pos n
  rw [sqrt_eq_rpow,← rpow_add hr,← rpow_add hr]
  congr 1
  unfold gain
  ring

theorem value_scale (hp : 2 < p) (s : ℝ) (n : ℕ) :
    radius n ^ (s-1) * √(radius n) ≤ radius n ^ gain p s := by
  have hr := radius_pos n
  rw [sqrt_eq_rpow,← rpow_add hr]
  exact rpow_le_rpow_of_exponent_ge hr (radius_le n)
    (by unfold gain; linarith [show 0 < 1/p from one_div_pos.mpr (by linarith)])

end Flux

end
end LSV.Calibration.CIR
