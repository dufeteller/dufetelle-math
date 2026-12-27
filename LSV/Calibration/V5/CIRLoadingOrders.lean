/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoading

/-!
# Two real initial orders and the extra inverse power from the CIR generator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace CIRLoading

variable (H : Inputs) {p m y z : ℝ}


structure Orders (H : Inputs) where
  p : ℝ
  m : ℝ
  pos : 0 < p
  strict : p < index H-1
  large : (1+p)/p < m

theorem admissible (h : 1 < index H) : Nonempty (Orders H) := by
  obtain ⟨p,hp,hp'⟩ := exists_between (sub_pos.mpr h)
  exact ⟨p,(1+p)/p+1,hp,hp',lt_add_one _⟩

namespace Orders
variable {H} (O : Orders H)

theorem m_one : 1 < O.m :=
  lt_trans ((lt_div_iff₀ O.pos).mpr (by linarith)) O.large

def endpoint := (1/O.m+1/(1+O.p))⁻¹

theorem endpoint_one : 1 < O.endpoint := by
  have hp := O.pos
  have hm := zero_lt_one.trans O.m_one
  rw [endpoint,one_lt_inv₀ (by positivity)]
  have he := (div_lt_iff₀ hp).mp O.large
  field_simp
  linarith

theorem below {β : ℝ} (hb : β < O.endpoint) :
    β/O.m+β/(1+O.p) < 1 := by
  have hp := O.pos
  have hm := zero_lt_one.trans O.m_one
  rw [endpoint,← one_div,lt_div_iff₀ (by positivity)] at hb
  exact (le_of_eq (by ring : β/O.m+β/(1+O.p) = β*(1/O.m+1/(1+O.p)))).trans_lt hb

def c := O.p*(H.κ*H.θ-(O.p+1)*H.σ^2/2)/2

theorem c_pos : 0 < O.c := by
  have h : O.p+1 < index H := by linarith [O.strict]
  have hu := (lt_div_iff₀ (sq_pos_of_pos H.hs)).mp h
  exact half_pos (mul_pos O.pos (by linarith))

def cost := 1 + O.m*(H.κ*H.θ+(O.m-1)*H.σ^2/2)+O.p*H.κ

theorem cost_pos : 0 < O.cost := by
  have := H.hk
  have := H.ht
  have := O.pos
  have := zero_lt_one.trans O.m_one
  have := sub_pos.mpr O.m_one
  unfold cost
  positivity

def R (y : ℝ) := W O.m O.p y + O.c*loss O.p y

theorem upper (hy : 0 < y) : W O.m O.p y ≤ O.R y :=
  le_add_of_nonneg_right (mul_nonneg O.c_pos.le (rpow_nonneg hy.le _))

theorem linear (hy : 0 < y) : y ≤ W O.m O.p y := by
  rcases le_total y 1 with h|h
  · exact h.trans (one hy)
  exact ((rpow_one y).symm.le.trans (rpow_le_rpow_of_exponent_le h O.m_one.le)).trans
    (Powers.large hy)

theorem generator (hy : 0 < y) :
    H.κ*(H.θ-y)*W₁ O.m O.p y + (H.σ*√y)^2/2*W₂ O.m O.p y + O.R y ≤
      O.cost*W O.m O.p y := by
  have hk := H.hk
  have ht := H.ht
  have hp := O.pos
  have hm := zero_lt_one.trans O.m_one
  have hf := sub_pos.mpr O.m_one
  have hl : y^(O.m-1) ≤ W O.m O.p y := by
    rcases le_total 1 y with h|h
    · exact (rpow_le_rpow_of_exponent_le h (by linarith : O.m-1 ≤ O.m)).trans (Powers.large hy)
    exact (rpow_le_one hy.le h hf.le).trans (one hy)
  have he : O.p*((O.p+1)*H.σ^2/2-H.κ*(H.θ-y))+O.c = O.p*H.κ*y-O.c := by
    unfold c
    ring
  have hs : y*loss O.p y = y^(-O.p) := by
    rw [loss,rpow_sub_one hy.ne',mul_div_cancel₀ _ hy.ne']
  rw [R,add_comm (W _ _ _),← add_assoc,action _ _ _ _ _ hy,he,sub_mul _ O.c,mul_assoc (O.p*H.κ) y,
    hs,cost]
  have hu : 0 ≤ O.c*loss O.p y := mul_nonneg O.c_pos.le (rpow_nonneg hy.le _)
  linarith only [hu,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ O.m*(H.κ*H.θ+(O.m-1)*H.σ^2/2) by positivity),
    mul_le_mul_of_nonneg_left (small (q := O.m) (p := O.p) hy)
      (show 0 ≤ O.p*H.κ by positivity),
    show 0 ≤ O.m*H.κ*y*y^(O.m-1) by positivity]

end Orders

end CIRLoading

end
end LSV.Calibration.V5
