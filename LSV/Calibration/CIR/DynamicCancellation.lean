/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicCharge

/-!
# Cancellation of the reciprocal projected mass in the chain rule source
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)


def fluxCost (P : Parameters) (u : ℝ) := coefficient P u * (3*C P.ν) * 6
def curvatureCost (P : Parameters) (u : ℝ) :=
  2*fluxCost P u * √(2*(C P.ν+3*C P.ν^2))

theorem fluxCost_pos (P : Parameters) (u : ℝ) : 0 < fluxCost P u := by
  have hc := zero_lt_one.trans_le (coefficient_one P u)
  have he := SmoothCut.pos P.ν
  unfold fluxCost
  positivity

theorem curvatureCost_pos (P : Parameters) (u : ℝ) : 0 < curvatureCost P u := by
  have hf := fluxCost_pos P u
  have he := SmoothCut.pos P.ν
  unfold curvatureCost
  positivity

theorem flow_total : ∀ᵐ z ∂U.law,
    |U.flow n z| ≤ fluxCost P D.H.hi*U.ratio n z*√(U.biased 0 z * U.total z) := by
  filter_upwards [U.paid_values,U.flow_six n] with z hz h
  have hb := U.ratio_pos n hz
  have hc := SmoothCut.pos P.ν
  have he := zero_lt_one.trans_le (coefficient_one P D.H.hi)
  have hj := U.total_score hz
  have hx := U.total_gradient n hz
  have hm := mul_le_mul_of_nonneg_left (U.total_mass hz) hb.le
  rw [← mul_div_assoc,← U.layer_ratio n hz] at hm
  have hl := mul_le_mul_of_nonneg_right (U.ratio_bounds n hz).1
    (sqrt_nonneg (U.biased 0 z * U.total z))
  have hsum : |U.J z| + √(radius n*U.biased n z*U.X z) + U.layer n z/√(U.M z) ≤
      6*U.ratio n z*√(U.biased 0 z * U.total z) := by linarith
  refine h.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  unfold fluxCost
  ring

theorem difference_total : ∀ᵐ z ∂U.law,
    |U.flow n z - U.ratio n z*U.flow 0 z| ≤
      2*fluxCost P D.H.hi*U.ratio n z*√(U.biased 0 z * U.total z) := by
  filter_upwards [U.flow_total n,U.flow_total 0,U.paid_values] with z h h' hz
  rw [U.ratio_zero hz,mul_one] at h'
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos (U.ratio_pos n hz)]
  exact (add_le_add h (mul_le_mul_of_nonneg_left h' (U.ratio_pos n hz).le)).trans_eq (by ring)

theorem cancellation (hz : U.Values z) :
    U.ratio n z*√(U.biased 0 z * U.total z)*√(U.X z/(radius n*U.biased n z)) ≤
      √(U.ratio n z/radius n)*U.total z := by
  have hb := U.ratio_pos n hz
  have hs := U.biased_pos 0 hz
  have hr := radius_pos n
  have ht := zero_lt_one.trans_le (U.total_bounds hz).1
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  rw [U.biased_ratio n hz]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  exact (U.total_bounds hz).2.2.1

theorem chain_error : ∀ᵐ z ∂U.law,
    |(U.flow n z - U.ratio n z*U.flow 0 z)*U.dLog n z| ≤
      curvatureCost P D.H.hi * √(U.ratio n z/radius n)*U.total z := by
  filter_upwards [U.paid_values,U.difference_total n,U.estimate_three n] with z hz hf hg
  rw [abs_mul]
  have hb := U.ratio_pos n hz
  have hc := SmoothCut.pos P.ν
  have hp := fluxCost_pos P D.H.hi
  have hk := curvatureCost_pos P D.H.hi
  rw [mul_assoc (curvatureCost ..)]
  refine (mul_le_mul hf hg (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (U.cancellation n hz) hk.le)
  unfold curvatureCost
  ring

end Quadratic.Construction
end
end LSV.Calibration.CIR
