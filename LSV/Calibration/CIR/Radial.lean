/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Perspective
import LSV.Calibration.CIR.Lyapunov

/-!
# Weighted and inverse-weight moments controlled by the Lyapunov cost
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice) {α b : ℝ}

def budget (α b : ℝ) (y : ℝ) := (1+Weighted.R α b y)*S.u y
def total (α b : ℝ) := ∫ y, S.budget α b y ∂ray

theorem budget_nonneg (α b : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ S.budget α b y := by
  have := S.u_pos hy
  unfold budget Weighted.R
  positivity

theorem total_ge (hi : Integrable (S.budget α b) ray) : 1 ≤ S.total α b := by
  rw [← S.probability]
  apply integral_mono_ae S.integrable hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  exact le_mul_of_one_le_left (S.u_pos hy).le (le_add_of_nonneg_right
    (by unfold Weighted.R; positivity))

theorem inverse_cost (hw : S.mode = .weighted) (hα : 0 < α)
    (hi : Integrable (S.budget α b) ray) :
    S.L⁻¹^α ≤ 2^α*S.total α b := by
  have he := S.perspective (p := α+1) (by linarith) (measurable_const (a := (1:ℝ)))
    (hi.const_mul ((2:ℝ)^α))
  have h (y : ℝ) (hy : 0 < y) :
      |(1:ℝ)|^(α+1)/(S.mode.w y)^(α+1-1) * S.u y ≤ 2^α * S.budget α b y := by
    rw [abs_one,one_rpow,add_sub_cancel_right,one_div,hw,Mode.w,budget,← mul_assoc,
      ← inv_rpow (by positivity : 0 ≤ y/(1+y)),
      show (y/(1+y))⁻¹ = 1+y⁻¹ by field_simp; ring]
    apply mul_le_mul_of_nonneg_right _ (S.u_pos hy).le
    apply (one_add_rpow_le _ _ (by positivity) hα.le).trans
    rw [inv_rpow hy.le,← rpow_neg hy.le]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_add_of_nonneg_right
      (rpow_nonneg hy.le b))) (by positivity)
  have hh := he h
  simp only [mul_one,S.probability,abs_one,one_rpow,add_sub_cancel_right,integral_const_mul,
    one_div] at hh
  rw [inv_rpow S.L_pos.le]
  exact hh

theorem first_cost (hw : S.mode = .weighted) (hb : 1 < b)
    (hi : Integrable (S.budget α b) ray) :
    |∫ y, S.u y * y ∂ray|^b / S.L^(b-1) ≤ 2^b*S.total α b := by
  rw [total,← integral_const_mul]
  apply S.perspective hb measurable_id (hi.const_mul _)
  intro y hy
  rw [hw,Mode.w,budget,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (S.u_pos hy).le
  change |y|^b / (y/(1+y))^(b-1) ≤ _
  rw [abs_of_pos hy,Real.div_rpow hy.le (by positivity),rpow_sub_one hy.ne' b,
    rpow_sub_one (by positivity : 1+y ≠ 0) b]
  have hp := rpow_pos_of_pos hy b
  have he : y^b / (y^b / y / ((1+y)^b/(1+y))) = y/(1+y)*(1+y)^b := by field_simp
  rw [he]
  refine (mul_le_of_le_one_left (by positivity) (Mode.weighted.bounds hy).2).trans ?_
  refine (one_add_rpow_le _ _ hy.le (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (le_add_of_nonneg_left (rpow_nonneg hy.le (-α)))) (by positivity)

end Slice

end
end LSV.Calibration.CIR
