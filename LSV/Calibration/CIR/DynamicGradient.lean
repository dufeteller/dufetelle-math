/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicRatios

/-!
# Price differentiation of the log ratios and estimate (10.3)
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
open SmoothCut (θ C window)
variable (n : ℕ)


def dLog (z : ℝ × ℝ) := U.response n z - U.response 0 z

theorem dLog_meas : Measurable (U.dLog n) :=
  (U.response_meas n).sub (U.response_meas 0)

theorem response_bound : ∀ᵐ z ∂U.law,
    U.response n z ^ 2 ≤ (C P.ν/radius n) * U.X z / U.biased n z := by
  filter_upwards [U.slope_bound (multiplier P n),U.paid_values] with z h hz
  have hp := U.biased_pos n hz
  have ht : U.dBiased n z ^ 2 ≤ U.biased n z * (C P.ν/radius n*U.X z) := h
  rw [response,div_pow]
  exact (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq (by field_simp)

theorem response_int (hw : Integrable U.burden U.law) :
    Integrable (U.response n) U.law := by
  have hc := div_pos (SmoothCut.pos P.ν) (radius_pos n)
  refine (integral_product_bound (U.energy_budget.1.integrable.const_mul (C P.ν/radius n))
    (hw.const_mul 3) (U.response_meas n).aestronglyMeasurable ?_).1
  filter_upwards [U.response_bound n,U.paid_values,U.burden_pos] with z hr hz hb
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  rw [div_eq_mul_inv] at hr
  refine ⟨mul_nonneg hc.le hx,by positivity,hr.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (U.reciprocal n hz) (mul_nonneg hc.le hx)

theorem log_biased (hw : Integrable U.burden U.law) :
    ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ
      (fun x => log (U.biased n (t,x))) (fun x => U.response n (t,x)) := by
  have hh := U.values
  rw [Sequence.base_plane] at hh
  filter_upwards [U.section_derivative (multiplier P n),U.local_paid (U.response_int n hw),
    Measure.ae_ae_of_ae_prod hh] with t ht hu he
  exact Projection.log_derivative ht (he.mono fun _ hx => U.biased_pos n hx) hu

theorem log_ratio (hw : Integrable U.burden U.law) :
    ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ
      (fun x => log (U.ratio n (t,x))) (fun x => U.dLog n (t,x)) := by
  have hh := U.values
  rw [Sequence.base_plane] at hh
  filter_upwards [U.log_biased n hw,U.log_biased 0 hw,Measure.ae_ae_of_ae_prod hh] with t ht hu he
  refine (ht.sub hu).replace ?_ EventuallyEq.rfl
  filter_upwards [he] with x hx
  rw [U.ratio_eq n hx,log_div (U.biased_pos n hx).ne' (U.biased_pos 0 hx).ne']

theorem estimate_three : ∀ᵐ z ∂U.law,
    |U.dLog n z| ≤ √(2*(C P.ν+3*C P.ν^2))*√(U.X z/(radius n*U.biased n z)) := by
  filter_upwards [U.response_bound n,U.response_bound 0,U.paid_values] with z h h' hz
  have hp := U.biased_pos n hz
  have hq := U.biased_pos 0 hz
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hc := SmoothCut.pos P.ν
  have hr := radius_pos n
  have h₀ := (U.ratio_bounds n hz).2
  rw [U.ratio_eq n hz] at h₀
  rw [show radius 0 = 1 by simp [radius],div_one] at h'
  have ha : U.response n z ^ 2 ≤ C P.ν*(U.X z/(radius n*U.biased n z)) :=
    h.trans_eq (by ring)
  have hb : U.response 0 z ^ 2 ≤ 3*C P.ν^2*(U.X z/(radius n*U.biased n z)) := by
    refine h'.trans ?_
    calc
      _ = C P.ν*(U.X z/U.biased n z)*(U.biased n z/U.biased 0 z) := by field_simp
      _ ≤ C P.ν*(U.X z/U.biased n z)*(3*C P.ν/radius n) :=
        mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),dLog]
  nlinarith only [ha,hb,sq_nonneg (U.response n z+U.response 0 z)]

end Quadratic.Construction
end
end LSV.Calibration.CIR
