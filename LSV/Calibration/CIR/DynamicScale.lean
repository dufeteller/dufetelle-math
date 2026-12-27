/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicExponents

/-!
# A resolution with geometric decay in both indices of (10.15)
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


def resolution (c r B : ℝ) := c*r^S.order*B^(-S.order)
def delta (N r B : ℝ) := r^S.gain*(N*B^(-p))^S.b
def decay (r B : ℝ) := r^S.η*B^(-S.η)
def fee (c N : ℝ) := (c^(-1-S.η)+1)*N^S.power + c*N + c
def cost (l N r B : ℝ) :=
  (√r * l^(-1-S.η) + B^w)*√N*S.delta N r B + l*√(B/r)*N + l

theorem admissible (hc : c ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1) (hb : 1 ≤ B) :
    S.resolution c r B ∈ Ioc (0:ℝ) 1 := by
  have hp := hr.1
  have h := hc.1
  have hu := zero_lt_one.trans_le hb
  have hs : 0 < S.order := by linarith [S.order_range.1]
  refine ⟨by unfold resolution; positivity,?_⟩
  have he := rpow_le_one hp.le hr.2 hs.le
  have hh := rpow_le_one_of_one_le_of_nonpos hb (neg_nonpos.mpr hs.le)
  exact (mul_le_of_le_one_right (by positivity) hh).trans
    ((mul_le_of_le_one_right h.le he).trans hc.2)

theorem decay_pos (hr : 0 < r) (hb : 0 < B) : 0 < S.decay r B := by unfold decay; positivity
theorem fee_pos (hc : 0 < c) (hn : 0 < N) : 0 < S.fee c N := by unfold fee; positivity

theorem powers (hr : r ∈ Ioc (0:ℝ) 1) (hb : 1 ≤ B) {u v : ℝ}
    (hu : S.η ≤ u) (hv : v ≤ -S.η) : r^u*B^v ≤ S.decay r B :=
  mul_le_mul (rpow_le_rpow_of_exponent_ge hr.1 hr.2 hu)
    (rpow_le_rpow_of_exponent_le hb hv) (rpow_nonneg (by linarith) _) (rpow_nonneg hr.1.le _)

theorem linear_term (hr : 0 < r) (hb : 0 < B) (c : ℝ) :
    S.resolution c r B * √(B/r) = c*S.decay r B := by
  rw [resolution,decay,sqrt_eq_rpow,div_rpow hb.le hr.le,div_eq_mul_inv,← rpow_neg hr.le,
    show S.order = 1/2+S.η from rfl,show -(1/2+S.η) = -S.η + -(1/2) by ring,
    rpow_add hr,rpow_add hb,rpow_neg hr.le,rpow_neg hb.le (1/2)]
  field_simp

theorem nonlinear_term (r : ℝ) (hb : 0 < B) (hn : 0 < N) :
    √N * S.delta N r B = N^S.power * (r^S.gain * B^(-(p*S.b))) := by
  rw [delta,sqrt_eq_rpow,mul_rpow hn.le (by positivity),← rpow_mul hb.le,
    power,rpow_add hn,neg_mul]
  ring

theorem time_term (hc : 0 < c) (hr : 0 < r) (hb : 0 < B) :
    √r * (S.resolution c r B)^(-1-S.η) * (r^S.gain * B^(-(p*S.b))) =
      c^(-1-S.η) * (r^(S.gain+1/2-S.order*(1+S.η)) * B^(S.order*(1+S.η)-p*S.b)) := by
  rw [resolution,sqrt_eq_rpow,mul_rpow (by positivity) (by positivity),
    mul_rpow hc.le (by positivity),← rpow_mul hr.le,← rpow_mul hb.le,
    show S.gain+1/2-S.order*(1+S.η) = S.gain+1/2+S.order*(-1-S.η) by ring,
    show S.order*(1+S.η)-p*S.b = -S.order*(-1-S.η)+ -(p*S.b) by ring,
    rpow_add hr,rpow_add hr,rpow_add hb]
  ring

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
