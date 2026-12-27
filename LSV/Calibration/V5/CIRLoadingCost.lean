/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoadingRatio

/-!
# Entropy and characteristic estimates for arbitrary nonnegative CIR loadings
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


def G (H : Inputs) := H.κ*H.θ+H.κ+H.σ^2

theorem G_pos (H : Inputs) : 0 < G H :=
  add_pos (add_pos (mul_pos H.hk H.ht) H.hk) (sq_pos_of_pos H.hs)

theorem characteristic {h : ℝ} (hh : 1 < h) (hh' : h < O.endpoint)
    (t x : ℝ) (hy : 0 < y) :
    (|(data H).b (t,x,y)|+(data H).eta (t,x,y)^2)^h ≤
      (G H)^h*2^h*2*O.R y := by
  have hk := H.hk
  have ht := H.ht
  have hp := G_pos H
  have hu : |H.κ*(H.θ-y)|+(H.σ*√y)^2 ≤ G H*(1+y) := by
    rw [abs_mul,abs_of_pos hk,mul_pow,sq_sqrt hy.le,G]
    have ha := abs_sub H.θ y
    rw [abs_of_pos ht,abs_of_pos hy] at ha
    linarith only [mul_le_mul_of_nonneg_left ha hk.le,show 0 ≤ H.κ*H.θ*y by positivity,
      hk,sq_nonneg H.σ]
  have hw : y^h ≤ O.R y := by
    rcases le_total y 1 with hz|hz
    · exact (rpow_le_one hy.le hz (zero_le_one.trans hh.le)).trans (O.one_R hy)
    exact (rpow_le_rpow_of_exponent_le hz (O.below_m (zero_lt_one.trans hh) hh').le).trans
      ((Powers.large hy).trans (O.upper hy))
  refine (rpow_le_rpow (by positivity) hu (zero_le_one.trans hh.le)).trans ?_
  rw [mul_rpow hp.le (by positivity),mul_assoc _ 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((one_add_rpow_le _ _ hy.le (zero_le_one.trans hh.le)).trans
    (mul_le_mul_of_nonneg_left (by linarith [O.one_R hy]) (by positivity))) (by positivity)

def E (H : Inputs) := 2*(H.κ*H.θ-H.σ^2/2)^2/H.σ^2+H.σ^2
def F (H : Inputs) := 2*H.κ^2/H.σ^2

theorem entropy_point (t x : ℝ) (hy : 0 < y) :
    (directions H).drift (t,x,y)^2+(directions H).mixed (t,x,y)^2 ≤
      E H*y⁻¹ + F H*y := by
  let a := H.κ*H.θ-H.σ^2/2
  have hs := H.hs
  have hd : (directions H).drift (t,x,y)^2 ≤ (2*a^2/H.σ^2)*y⁻¹ + F H*y := by
    change ((H.κ*(H.θ-y)-H.σ^2/2)/(H.σ*√y))^2 ≤ _
    rw [div_pow,mul_pow,sq_sqrt hy.le,show H.κ*(H.θ-y)-H.σ^2/2 = a-H.κ*y by unfold a;ring,F]
    field_simp
    linarith only [sq_nonneg (a+H.κ*y)]
  unfold E
  unfold a at hd
  linarith only [hd,mixed_bound H t x hy]

def fee := (E H*O.B+F H)/(1-|H.ρ|)

theorem fee_pos : 0 < O.fee := by
  have hb := zero_lt_one.trans_le O.B_one
  have hg := sub_pos.mpr H.hr
  have hs := H.hs
  unfold fee E F
  positivity

theorem entropy (t x : ℝ) (hy : 0 < y) :
    ((directions H).drift (t,x,y)^2+(directions H).mixed (t,x,y)^2) / (1-|H.ρ|) ≤
      O.fee*O.R y := by
  have h₁ := O.inverse_power hy one_pos O.endpoint_one
  rw [rpow_neg_one] at h₁
  rw [fee,div_mul_eq_mul_div,add_mul,mul_assoc]
  exact div_le_div_of_nonneg_right ((entropy_point t x hy).trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by unfold E; positivity))
    (mul_le_mul_of_nonneg_left ((O.linear hy).trans (O.upper hy)) (by unfold F; positivity))))
      (sub_nonneg.mpr H.hr.le)

end Orders

end CIRLoading

end
end LSV.Calibration.V5
