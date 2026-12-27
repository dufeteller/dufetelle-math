/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxScale

/-!
# Joint charge for the value and derivative errors on adjacent scales
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Flux
variable {p r s ε E D X H J B a : ℝ}


def charge (p H ε E J B : ℝ) :=
  ε*(2*H+5)*E + (2*ε/ε^p)*|J|^p + (1/ε)*B^2

theorem charge_nonneg (hε : 0 < ε) (he : 0 ≤ E) (hh : 0 ≤ H) (p J B : ℝ) :
    0 ≤ charge p H ε E J B := by unfold charge; positivity

variable {n j : ℕ}

theorem scaled_value (hp : 2 < p) (hε : 0 < ε) (he : 0 ≤ E)
    (hj : j = n ∨ j = n+1)
    (hx : |X| ≤ (2+4*|log (radius j)|)*√(radius j*E)) (s B : ℝ) :
    |radius n^(s-1)*B*X| ≤ fee p s n * (ε*E + 1/ε*B^2) := by
  obtain ⟨hl,_,hh⟩ := nearby hj
  have hr := radius_pos n
  have ha := radius_pos j
  have hv : |X| ≤ loss n * √(radius n) * √E := by
    rw [mul_assoc,← sqrt_mul hr.le]
    exact hx.trans (mul_le_mul hh (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hl he))
      (sqrt_nonneg _) (by unfold loss; positivity))
  have hi := value_payment hε (show 0 ≤ loss n * √(radius n) by unfold loss; positivity) he hv B
  rw [mul_assoc,abs_mul,abs_of_pos (rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  rw [← mul_assoc,mul_comm (loss n),← mul_assoc]
  have hu := one_pos.trans_le (loss_ge n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (value_scale hp s n) hu.le)
    (by positivity)

theorem scaled_charge (hp : 2 < p) (hε : 0 < ε) (he : 0 ≤ E)
    (hj : j = n ∨ j = n+1)
    (hd : 0 < D) (hi : D ≤ 4*E) (hu : D ≤ 1/radius j)
    (hx : radius j*X^2 ≤ H*E*D)
    (hv : |a| ≤ (2+4*|log (radius j)|)*√(radius j*E)) (s J B : ℝ) :
    |radius n^s*J*X + radius n^(s-1)*B*a| ≤ fee p s n * charge p H ε E J B := by
  have hr := radius_pos n
  have hu' : D ≤ 2/radius n := hu.trans ((div_le_div_iff₀ (radius_pos j) hr).mpr
    (by linarith [(nearby hj).2.1]))
  have hx' : radius n*X^2 ≤ 2*H*E*D := by
    nlinarith only [hx,mul_le_mul_of_nonneg_right (nearby hj).2.1 (sq_nonneg X)]
  have hu := derivative_payment hp hr hε he hd hi hu' hx' J
  have hk : radius n^gain p s ≤ fee p s n :=
    le_mul_of_one_le_right (by positivity) (loss_ge n)
  refine (abs_add_le ..).trans ?_
  rw [derivative_scale p s n,mul_assoc,mul_assoc (radius n ^ gain p s),abs_mul,
    abs_of_pos (rpow_pos_of_pos hr _),← mul_assoc (√(radius n) * radius n^(1/p))]
  refine le_trans (add_le_add (mul_le_mul hk hu (abs_nonneg _) (fee_pos _ _ _).le)
    (scaled_value hp hε he hj hv s B)) ?_
  unfold charge
  exact le_of_eq (by ring)

end Flux

end
end LSV.Calibration.CIR
