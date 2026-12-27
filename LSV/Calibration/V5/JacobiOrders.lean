/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Jacobi

/-!
# The two Jacobi indices and the action on each inverse power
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
namespace Jacobi

variable (H : Inputs) {t x y z p q : ℝ}


def index (m : ℝ) := 2*H.κ*m/(H.σ^2*χ H)
def leading (m p : ℝ) := H.σ^2*χ H*p*(index H m-1-p)/2

structure Orders (H : Inputs) where
  p : ℝ
  q : ℝ
  hp : 0 < p
  hq : 0 < q
  below : p < index H (L H H.θ)-1
  above : q < index H (R H H.θ)-1
  c : ℝ
  e : ℝ
  hc : 0 < c
  he : 0 < e
  smallLeft : c < leading H (L H H.θ) p
  smallRight : e < leading H (R H H.θ) q

theorem leading_pos {m : ℝ} (hp : 0 < p) (hu : p < index H m-1) :
    0 < leading H m p := by
  have := χ_pos H
  have := H.hs
  have := sub_pos.mpr hu
  unfold leading
  positivity

theorem admissible (hl : 1 < index H (L H H.θ)) (hr : 1 < index H (R H H.θ)) :
    Nonempty (Orders H) := by
  obtain ⟨p,hp,hp'⟩ := exists_between (sub_pos.mpr hl)
  obtain ⟨q,hq,hq'⟩ := exists_between (sub_pos.mpr hr)
  obtain ⟨c,hc,hc'⟩ := exists_between (leading_pos H hp hp')
  obtain ⟨e,he,he'⟩ := exists_between (leading_pos H hq hq')
  exact ⟨p,q,hp,hq,hp',hq',c,e,hc,he,hc',he'⟩

def first (p z : ℝ) := -p*z^(-p-1)
def second (p z : ℝ) := p*(p+1)*z^(-p-1-1)
def rate (p : ℝ) := p*(H.κ-H.σ^2*(1+p)/(2*divisor H))

theorem action (m p : ℝ) (hz : 0 < z) :
    H.κ*(m-z)*first p z + H.σ^2*(z*(width H-z)/divisor H)/2*second p z =
      -(leading H m p)*loss p z + rate H p*z^(-p) := by
  have hd := divisor_pos H
  have hs := H.hs
  have hw := width_pos H
  unfold first second leading index χ loss rate
  rw [rpow_sub_one hz.ne' (-p-1),rpow_sub_one hz.ne' (-p)]
  field_simp
  ring

theorem estimate {m c : ℝ} (hp : 0 < p) (hc : c < leading H m p) (hz : 0 < z) :
    H.κ*(m-z)*first p z + H.σ^2*(z*(width H-z)/divisor H)/2*second p z + c*loss p z ≤
      p*H.κ*z^(-p) := by
  have hd := divisor_pos H
  have hu : rate H p ≤ p*H.κ := mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) hp.le
  rw [action H m p hz]
  linarith only [mul_le_mul_of_nonneg_right hc.le (show 0 ≤ loss p z by unfold loss; positivity),
    mul_le_mul_of_nonneg_right hu (rpow_pos_of_pos hz (-p)).le]

namespace Orders
variable {H} (O : Orders H)

def U (y : ℝ) := 1+L H y^(-O.p)+R H y^(-O.q)
def Uy (y : ℝ) := first O.p (L H y)-first O.q (R H y)
def Uyy (y : ℝ) := second O.p (L H y)+second O.q (R H y)
def cost := 1+O.p*H.κ+O.q*H.κ
def budget (y : ℝ) := O.U y+O.c*loss O.p (L H y)+O.e*loss O.q (R H y)
def endpoint := min (1+O.p) (1+O.q)

theorem one (hy : y ∈ I H) : 1 ≤ O.U y := by
  have := lower H hy
  have := upper H hy
  unfold U
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem dominates (hy : y ∈ I H) : O.U y ≤ O.budget y := by
  have := O.hc
  have := O.he
  have := lower H hy
  have := upper H hy
  unfold budget loss
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem endpoint_one : 1 < O.endpoint := lt_min (by linarith [O.hp]) (by linarith [O.hq])

end Orders

end Jacobi


end
end LSV.Calibration.V5
