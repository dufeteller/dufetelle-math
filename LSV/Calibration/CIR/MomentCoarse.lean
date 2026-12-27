/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentBudget

/-!
# Spatial integration at the coarsest level and estimate (59)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0} (n : ℕ)

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}


include R in
theorem estimate_fifty_nine (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    |U.regular| ≤ √(expense58 P.ν b B H)/2 * U.N^(1/2+1/(2*b)) := by
  have hw := U.estimate_fifty_eight 0 R h ht
  rw [U.service_zero] at hw
  have hh := integral_product_bound U.energy_budget.1.integrable hw.integrable
    (U.J_meas.mul (U.grad_meas 0)).aestronglyMeasurable (by
      filter_upwards [U.burden_pos,U.grad_estimate le_rfl] with z hz he
      exact ⟨U.energy.row_positive _ _,hz,he⟩)
  have he := integral_nonneg_of_ae U.burden_pos
  have hn := one_pos.trans_le U.one_le
  have hc := expense58_pos P b B H
  have hu := hh.2.trans (mul_le_mul U.energy_budget.1.upper hw.upper he hn.le)
  rw [U.regular_eq hw.integrable,integral_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi : |∫ z, U.J z * U.grad 0 z ∂U.law| ≤ √(U.N*(expense58 P.ν b B H*U.N^(1/b))) :=
    by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hu
  refine (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.sqrt_mul hn.le,Real.sqrt_mul hc.le,rpow_add hn,← sqrt_eq_rpow,
    Real.sqrt_eq_rpow (U.N^(1/b)),← rpow_mul hn.le,show 1/b*(1/2)=1/(2*b) by ring]
  ring

theorem first_inverse :
    U.InverseMoment 1 (Truncated.cost P.ν*(mass D.T m+1)) := by
  have hc := Truncated.cost_pos P.positive
  have hm : 0 < mass D.T m := by have := D.pos; unfold mass; positivity
  have hh := (U.one_budget.add U.energy_budget.2).scale hc.le
  unfold InverseMoment
  simp only [rpow_neg_one]
  obtain ⟨hi,hb⟩ := hh.dominate U.ℒ_meas.inv.aestronglyMeasurable (by
    filter_upwards [U.paid_values] with z hz
    obtain ⟨Q,_,hI,hL,_⟩ := hz.profile
    have hu := Truncated.inverse Q 0
    rw [hL,U.layer_zero,hI,show radius 0 = 1 by simp [radius],one_mul] at hu
    rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (U.ℒ_bounds hz.fibre).1)]
    exact hu)
  refine ⟨hi,(le_abs_self _).trans (hb.trans ?_)⟩
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (le_mul_of_one_le_right hm.le U.one_le) _) hc.le

theorem split_signed : U.signed = U.regular - U.singular :=
  U.separate le_rfl U.first_inverse
end Quadratic.Construction
end
end LSV.Calibration.CIR
