/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiPotential

/-!
# Partial fractions at both Jacobi endpoints and inverse moments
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


theorem fractions (hy : y ∈ I H) :
    (J H y)⁻¹ = (χ H)⁻¹*((L H y)⁻¹+(R H y)⁻¹) := by
  have hl := lower H hy
  have hr := upper H hy
  have hd := divisor_pos H
  have hw := width_pos H
  rw [χ,J]
  field_simp
  nlinarith [sum H y]

theorem distance {c B β K : ℝ} (hz : 0 < z) (hc : 0 < c) (hu : 1 ≤ B)
    (he : c*loss p z ≤ B) (hk : 1+c⁻¹ ≤ K)
    (hb : 0 < β) (hh : β < 1+p) : z⁻¹^β ≤ K*B := by
  have hi := inv_pos.mpr hc
  rcases le_total 1 z⁻¹ with h|h
  · have hh' : z⁻¹^(1+p) = loss p z := by
      rw [inv_rpow hz.le,← rpow_neg hz.le,loss,show -(1+p) = -p-1 by ring]
    refine (rpow_le_rpow_of_exponent_le h hh.le).trans ?_
    rw [hh']
    have hv := mul_le_mul_of_nonneg_left he hi.le
    rw [inv_mul_cancel_left₀ hc.ne'] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  exact (rpow_le_one (by positivity) h hb.le).trans
    (one_le_mul_of_one_le_of_one_le (by linarith) hu)

namespace Orders
variable {H} (O : Orders H)

def K := 1+O.c⁻¹+O.e⁻¹
def factor (β : ℝ) := (2/χ H)^β * O.K

theorem one_budget (hy : y ∈ I H) : 1 ≤ O.budget y := (O.one hy).trans (O.dominates hy)

theorem factor_pos (β : ℝ) : 0 < O.factor β := by
  have := χ_pos H
  have := O.hc
  have := O.he
  unfold factor K
  positivity

theorem inverse {β : ℝ} (hy : y ∈ I H) (hb : 0 < β) (hh : β < O.endpoint) :
    (J H y)⁻¹^β ≤ O.factor β*O.budget y := by
  have hc := O.hc
  have he := O.he
  have hl := lower H hy
  have hr := upper H hy
  have hu := zero_le_one.trans (O.one hy)
  have hk := χ_pos H
  have ha := distance hl hc (O.one_budget hy)
    (show O.c*loss O.p (L H y) ≤ O.budget y by
      unfold budget; linarith [show 0 ≤ O.e*loss O.q (R H y) by unfold loss; positivity])
    (show 1+O.c⁻¹ ≤ O.K by unfold K; linarith [inv_pos.mpr he]) hb (lt_min_iff.mp hh).1
  have hd := distance hr he (O.one_budget hy)
    (show O.e*loss O.q (R H y) ≤ O.budget y by
      unfold budget; linarith [show 0 ≤ O.c*loss O.p (L H y) by unfold loss; positivity])
    (show 1+O.e⁻¹ ≤ O.K by unfold K; linarith [inv_pos.mpr hc]) hb (lt_min_iff.mp hh).2
  let m := max (L H y)⁻¹ (R H y)⁻¹
  have hm : 0 < m := lt_of_lt_of_le (inv_pos.mpr hl) (le_max_left _ _)
  have hm' : m^β ≤ O.K*O.budget y := by
    unfold m
    rcases max_choice (L H y)⁻¹ (R H y)⁻¹ with h|h <;> rw [h] <;> assumption
  have hw : (J H y)⁻¹ ≤ 2/χ H*m := by
    rw [fractions H hy,div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (L H y)⁻¹ (R H y)⁻¹)
        (inv_pos.mpr hk).le,
      mul_le_mul_of_nonneg_left (le_max_right (L H y)⁻¹ (R H y)⁻¹) (inv_pos.mpr hk).le]
  refine (rpow_le_rpow (inv_pos.mpr (J_pos H hy)).le hw hb.le).trans ?_
  rw [mul_rpow (by positivity) hm.le,factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm' (by positivity)

end Orders

end Jacobi


end
end LSV.Calibration.V5
