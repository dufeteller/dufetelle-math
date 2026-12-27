/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoadingDirections

/-!
# A two-sided power bound for the variance quotient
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

namespace Orders
variable {H : Inputs} (O : Orders H) {p m y z : ℝ}


def B := 1+O.c⁻¹

theorem B_one : 1 ≤ O.B := le_add_of_nonneg_right (inv_pos.mpr O.c_pos).le

theorem one_R (hy : 0 < y) : 1 ≤ O.R y := (one hy).trans (O.upper hy)

theorem M (hy : 0 < y) : y^O.m ≤ O.B*O.R y :=
  ((Powers.large hy).trans (O.upper hy)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (O.one_R hy)) O.B_one)

theorem inverse (hy : 0 < y) : y⁻¹^(1+O.p) ≤ O.B*O.R y := by
  rw [inv_rpow hy.le,← rpow_neg hy.le,show -(1+O.p) = -O.p-1 by ring]
  change loss O.p y ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show O.c⁻¹ ≤ O.B from
    le_add_of_nonneg_left zero_le_one) (zero_le_one.trans (O.one_R hy)))
  rw [← div_eq_inv_mul,le_div_iff₀' O.c_pos]
  exact le_add_of_nonneg_left (zero_le_one.trans (one hy))

theorem below_m {β : ℝ} (hb : 0 < β) (h : β < O.endpoint) : β < O.m := by
  have hp := O.pos
  exact (div_lt_one (zero_lt_one.trans O.m_one)).mp
    (by linarith [O.below h,show 0 < β/(1+O.p) by positivity])

theorem inverse_power {β : ℝ} (hy : 0 < y) (hb : 0 < β) (h : β < O.endpoint) :
    y^(-β) ≤ O.B*O.R y := by
  have hp := O.pos
  have hm := zero_lt_one.trans O.m_one
  have he : β < 1+O.p := (div_lt_one (by positivity)).mp
    (by linarith [O.below h,div_pos hb hm])
  rw [rpow_neg hy.le,← inv_rpow hy.le]
  rcases le_total 1 y⁻¹ with h₁|h₁
  · exact (rpow_le_rpow_of_exponent_le h₁ he.le).trans (O.inverse hy)
  exact (rpow_le_one (by positivity) h₁ hb.le).trans
    (one_le_mul_of_one_le_of_one_le O.B_one (O.one_R hy))

theorem quotient {β : ℝ} (hy : 0 < y) (hz : 0 < z) (hb : 0 < β) (h : β < O.endpoint) :
    (y/z)^β ≤ O.B*(O.R y+O.R z) := by
  let A := O.B*(O.R y+O.R z)
  have hc := O.B_one
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hc (by linarith [O.one_R hy,O.one_R hz])
  have ha' := zero_lt_one.trans_le ha
  have hm := zero_lt_one.trans O.m_one
  have hp := O.pos
  have h₁ : y ≤ A^(1/O.m) := Series.root_le hy hm
    ((O.M hy).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (zero_le_one.trans (O.one_R hz))) (zero_le_one.trans hc)))
  have h₂ : z⁻¹ ≤ A^(1/(1+O.p)) := Series.root_le (inv_pos.mpr hz) (by positivity)
    ((O.inverse hz).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (zero_le_one.trans (O.one_R hy))) (zero_le_one.trans hc)))
  rw [div_eq_mul_inv]
  refine (rpow_le_rpow (by positivity)
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hb.le).trans ?_
  rw [← rpow_add ha',← rpow_mul ha'.le,show (1/O.m+1/(1+O.p))*β = β/O.m+β/(1+O.p) by ring]
  exact (rpow_le_rpow_of_exponent_le ha (O.below h).le).trans_eq (rpow_one _)

theorem variance_bound {β : ℝ} (hy : 0 < y) (hz : 0 < z) (hb : 0 < β) (h : β < O.endpoint) :
    (variance H y/variance H z)^β ≤ O.B*(O.R y+O.R z) := by
  have hv (u : ℝ) (hu : 0 < u) : 0 < variance H u := div_pos (sq_pos_of_pos (positive H hu)) hu
  refine (rpow_le_rpow (div_pos (hv _ hy) (hv _ hz)).le (ratio_bound H hy hz) hb.le).trans ?_
  rcases le_total (z/y) (y/z) with h₁|h₁
  · rw [max_eq_left h₁]
    exact O.quotient hy hz hb h
  rw [max_eq_right h₁,add_comm]
  exact O.quotient hz hy hb h

theorem powers {β : ℝ} (hb : 1 < β) (h : β < O.endpoint) :
    ∃ C > (0:ℝ), ∀ w ∈ (data H).domain, ∀ z ∈ (data H).I,
      ((data H).gap w * (data H).eta w^2)^(-β) +
        ((data H).ratio w z / (data H).gap (w.1,w.2.1,z))^β ≤
        C*(O.potential.R (w.1,w.2.2)+O.potential.R (w.1,z)) := by
  let g := 1-|H.ρ|
  have hg : 0 < g := sub_pos.mpr H.hr
  have hs := H.hs
  have hB := zero_lt_one.trans_le O.B_one
  have hp := zero_lt_one.trans hb
  refine ⟨((g*H.σ^2)^(-β)+g^(-β))*O.B,by positivity,fun w hw z hz => ?_⟩
  have hy : 0 < w.2.2 := hw.2
  have ht : 0 < z := hz
  have hv : 0 < variance H w.2.2/variance H z :=
    div_pos ((data H).V_pos _ hw.1 w.2.1 _ hw.2) ((data H).V_pos _ hw.1 w.2.1 _ hz)
  change (g*(H.σ*√w.2.2)^2)^(-β)+(variance H w.2.2/variance H z/g)^β ≤
    _*(O.R w.2.2 + O.R z)
  rw [mul_pow,sq_sqrt hy.le,← mul_assoc,mul_rpow (by positivity) hy.le,
    div_rpow hv.le hg.le,div_eq_mul_inv ((variance H w.2.2/variance H z)^β),
    ← rpow_neg hg.le,mul_comm _ (g^(-β)),mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((O.inverse_power hy hp h).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one.trans (O.one_R ht))) hB.le))
    (by positivity)) (mul_le_mul_of_nonneg_left (O.variance_bound hy ht hp h) (by positivity))

end Orders
end CIRLoading
end
end LSV.Calibration.V5
