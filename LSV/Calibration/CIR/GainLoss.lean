/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainPowers

/-!
# Summable rates for the two terms in the scaled pairing
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le loss loss_ge)
namespace Gain
variable {ν s p : ℝ} {m n j : ℕ}

variable {r L M I u X d E A N a v : ℝ}


def rate (ν : ℝ) (j : ℕ) := 4+2*(order ν+1)*|log (radius j)|

theorem rate_pos (ν : ℝ) (j : ℕ) : 0 < rate ν j := by
  have ha : 0 < order ν := one_pos.trans_le (le_max_left ..)
  unfold rate
  positivity

theorem summable_rate (ν : ℝ) (ha : 0 < a) :
    Summable (fun n => rate ν n * radius n^a) := by
  have he : Flux.gain 2 (a+1) = a := by unfold Flux.gain; ring
  have hh := (Flux.fees (p := 2) (s := a+1) (by linarith)).mul_left (order ν+1)
  apply Summable.of_nonneg_of_le _ _ hh
  · intro j
    exact mul_nonneg (rate_pos _ _).le (rpow_nonneg (radius_pos j).le _)
  intro j
  have h := (Flux.nearby (n := j) (j := j) (.inl rfl)).2.2
  have ho : 1 ≤ order ν := le_max_left ..
  rw [Flux.fee,he,mul_comm (radius j^a),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (radius_pos j).le a)
  unfold rate
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ order ν+1 by linarith),
    mul_nonneg (show 0 ≤ order ν+1 by linarith) (abs_nonneg (log (radius j))),ho]

theorem summable_power (ha : 0 < a) : Summable (fun n => radius n^a) := by
  refine Summable.of_nonneg_of_le (fun n => rpow_nonneg (radius_pos n).le _) ?_
    (summable_rate 1 ha)
  intro n
  exact le_mul_of_one_le_left (rpow_nonneg (radius_pos _).le _) (by
    simp only [rate,order,max_self]; linarith [abs_nonneg (log (radius n))])

theorem rate_le (ν : ℝ) (j : ℕ) : 2 ≤ rate ν j := by
  have ha : 0 < order ν := one_pos.trans_le (le_max_left ..)
  unfold rate
  exact (by norm_num : (2:ℝ) ≤ 4).trans (le_add_of_nonneg_right (by positivity))

namespace Choice
variable (G : Choice ν s m)

def offset (s : ℝ) (b : ℝ) := (2:ℝ)^s*2^(b*s)

def priceFee (j : ℕ) := offset s G.b * radius j^(G.b*s-beta ν m)
def factorFee (j : ℕ) := rate ν j * radius j^(eta ν m-G.b*(1-s))

theorem price_summable : Summable G.priceFee :=
  (summable_power (sub_pos.mpr G.price)).mul_left _

theorem factor_summable : Summable G.factorFee :=
  summable_rate ν (sub_pos.mpr G.factor)

theorem price_bound (hj : j = n ∨ j = n+1) :
    radius (G.slot n)^s * radius j^(-beta ν m) ≤ G.priceFee j := by
  have hn := radius_pos n
  have hr := radius_pos j
  have ht := (Flux.nearby hj).2.1
  have h₁ := rpow_le_rpow (radius_pos _).le (G.between n).2 G.regular.1.le
  rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hn.le] at h₁
  have h₂ := rpow_le_rpow hn.le ht (mul_pos G.b_pos G.regular.1).le
  rw [mul_rpow (by norm_num) hr.le] at h₂
  refine (mul_le_mul_of_nonneg_right (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (rpow_nonneg hr.le (-beta ν m))).trans_eq ?_
  rw [priceFee,offset,sub_eq_add_neg,rpow_add hr]
  ring

theorem factor_bound (hj : j = n ∨ j = n+1) :
    radius (G.slot n)^(s-1) * (rate ν j * radius j^eta ν m) ≤ G.factorFee j := by
  have hr := radius_pos j
  have h₁ := (rpow_le_rpow hr.le (Flux.nearby hj).1 G.b_pos.le).trans (G.between n).1
  have h₂ := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hr _) h₁ (sub_nonpos.mpr G.regular.2.le)
  rw [← rpow_mul hr.le] at h₂
  refine (mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (rate_pos ν j).le (rpow_nonneg hr.le (eta ν m)))).trans_eq ?_
  rw [mul_left_comm,← rpow_add hr,factorFee,show G.b*(s-1)+eta ν m = eta ν m-G.b*(1-s) by ring]

end Choice

end Gain
end
end LSV.Calibration.CIR
