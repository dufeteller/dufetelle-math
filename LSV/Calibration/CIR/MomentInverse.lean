/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothDifference

/-!
# Inverse mass bound in (57), including the coarsest cutoff
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (L U θ C)
namespace Truncated
variable {ν b r t x y : ℝ} (Q : Profile ν) (n : ℕ)


open SmoothCut (mass motion motion_int identity taper taper_bounds cut mass_int τ_zero cut_bounds)

theorem weighted (hr : 0 < r) :
    ν^2*(1-mass Q r)^2 ≤ 9*r*mass Q r*Q.I := by
  have hn := Q.positive
  have hi : Integrable Q.cost ray := Q.energy
  have hj : (motion Q r)^2 ≤ (∫ y, 9*r*(cut ν r y*Q.u y) ∂ray)*Q.I := by
    refine (integral_product_bound ((mass_int Q hr).const_mul (9*r)) hi
      (motion_int Q hr).aestronglyMeasurable ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := Q.u_nonneg hy
    have hc := Q.cost_nonneg hy
    have hp : 0 < y := hy
    have hh := (cut_bounds hn hr hp).1.1
    refine ⟨by positivity,hc,?_⟩
    rw [mul_pow,Q.work_sq,Q.flux_eq hp]
    by_cases h : y ≤ 2*r
    · have ht := sq_le_sq.mpr ((SmoothCut.taper_bounds hr hp).trans_eq abs_one.symm)
      have he := (div_le_iff₀ (by positivity : 0 < r+y)).mp (cut_bounds hn hr hp).2.2.1
      have hf : y ≤ 9*r*cut ν r y := by nlinarith
      rw [← mul_assoc (9*r)]
      exact (mul_le_of_le_one_left (by positivity) (ht.trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hu) hc)
    have ht := τ_zero ((le_div_iff₀ hr).mpr (le_of_not_ge h))
    rw [SmoothCut.taper,ht,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  rw [integral_const_mul] at hj
  rw [← mul_pow,identity Q hr,neg_sq]
  exact hj

def cost (ν : ℝ) := 18*C ν*(2+36/ν^2)

theorem cost_pos (hν : 0 < ν) : 0 < cost ν := by
  have := SmoothCut.pos ν
  unfold cost
  positivity

theorem inverse_product : 1 ≤ cost ν * (1+radius n*Q.I)*L Q n := by
  have hn := Q.positive
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => Q.cost_nonneg hy))
  have hr := radius_pos n
  have hl := (SmoothCut.L_bounds Q (n+1)).1
  have hc := SmoothCut.pos ν
  have ht := weighted Q (radius_pos (n+1))
  rw [← SmoothCut.L_next,SmoothCut.next] at ht
  have ha : 1 ≤ (2+36/ν^2)*(1+radius n*Q.I)*L Q (n+1) := by
    have hh : (1-L Q (n+1))^2 ≤ 36/ν^2*(radius n*Q.I*L Q (n+1)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith only [ht,mul_nonneg (mul_nonneg hr.le hi) hl]
    nlinarith only [hh,sq_nonneg (L Q (n+1)),mul_nonneg (mul_nonneg hr.le hi) hl,
      mul_nonneg (by positivity : 0 ≤ 36/ν^2) hl]
  refine ha.trans ((mul_le_mul_of_nonneg_left (SmoothCut.L_comparable Q n).1
    (by positivity : 0 ≤ (2+36/ν^2)*(1+radius n*Q.I))).trans_eq ?_)
  unfold cost
  ring

theorem positive : 0 < L Q n := by
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => Q.cost_nonneg hy))
  have := cost_pos Q.positive
  have := radius_pos n
  exact pos_of_mul_pos_right (one_pos.trans_le (inverse_product Q n)) (by positivity)

theorem inverse : (L Q n)⁻¹ ≤ cost ν*(1+radius n*Q.I) :=
  (inv_le_iff_one_le_mul₀ (positive Q n)).mpr (inverse_product Q n)

end Truncated
end
end LSV.Calibration.CIR
