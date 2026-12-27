/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualPower

/-!
# Absorption of the mixed power in the adjoint energy identity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


theorem power_young (hp : 2 < p) (hK : 0 < K) (x y : ℝ) :
    K*|x|^(p-2)*y^2 ≤ |x|^p/2 +
      K*(√(2*K))^(p-2)*|y|^p := by
  have hh (u : ℝ) : |u|^(p-2)*u^2 = |u|^p := by
    rw [← sq_abs u,← rpow_two,← rpow_add_of_nonneg (abs_nonneg _)
      (by linarith : 0 ≤ p-2) (by norm_num : (0:ℝ) ≤ 2),sub_add_cancel]
  rcases le_total (2*K*y^2) (x^2) with h|h
  · have he := mul_le_mul_of_nonneg_left h (rpow_nonneg (abs_nonneg x) (p-2))
    rw [hh x] at he
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have he : |x| ≤ √(2*K)*|y| := by
    rw [← sqrt_sq_eq_abs x]
    exact (sqrt_le_sqrt h).trans_eq (by rw [sqrt_mul (by positivity),sqrt_sq_eq_abs])
  apply le_add_of_nonneg_of_le (by positivity)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (abs_nonneg _) he (sub_nonneg.mpr hp.le)) hK.le) (sq_nonneg y)
  rw [mul_rpow (by positivity) (abs_nonneg _)] at hu
  refine hu.trans_eq ?_
  rw [← hh y]
  ring

def charge (p m : ℝ) := p*(p-1)/m
def constant (p m : ℝ) := charge p m*(√(2*charge p m))^(p-2)

theorem charge_pos (hp : 2 < p) (hm : 0 < m) : 0 < charge p m :=
  div_pos (mul_pos (by linarith) (by linarith)) hm

theorem point_energy (hp : 2 < p) (hm : 0 < m) {b t : ℝ} (hb : m ≤ b) (ht : t ∈ time 1)
    (x y z : ℝ) :
    t*p*((p-1)*|x|^(p-2)*z)*(b*z+y) ≤ |x|^p/2 + constant p m*|y|^p := by
  have hx : -(z*(b*z+y)) ≤ y^2/m := by
    rw [le_div_iff₀ hm]
    nlinarith only [sq_nonneg (m*z+y),mul_le_mul_of_nonneg_right hb
      (mul_nonneg hm.le (sq_nonneg z)),sq_nonneg (m*z),sq_nonneg y]
  have hu : -t * (-(z*(b*z+y))) ≤ y^2/m :=
    (mul_le_mul_of_nonneg_left hx (by linarith [ht.2])).trans
      (mul_le_of_le_one_left (by positivity) (by linarith [ht.1]))
  have hc : 0 < p*(p-1) := mul_pos (by linarith) (by linarith)
  refine le_trans ?_ (power_young hp (charge_pos hp hm) x y)
  unfold charge
  convert mul_le_mul_of_nonneg_left hu
    (mul_nonneg hc.le (rpow_nonneg (abs_nonneg x) (p-2))) using 1 <;> ring

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
