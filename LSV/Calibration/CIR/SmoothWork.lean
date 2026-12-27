/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothSecond

/-!
# Testing the vertical profile against a derivative of the mass cutoff
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}

open Flux (radius radius_pos radius_le radius_limit)

variable (Q : Profile ν) (n : ℕ)


def work := ∫ y, deriv (θ ν n) y * Q.work y ∂ray

theorem work_int : Integrable (fun y => deriv (θ ν n) y * Q.work y) ray :=
  Q.cauchy.1.bdd_mul (measurable_deriv _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => (θ_bounds n Q.positive hy).1)

theorem work_estimate : |work Q n| ≤ 2*C ν*√(Q.I/radius n) := by
  have hh : Integrable Q.u ray := Q.density
  have hr := radius_pos n
  have hc := pos ν
  have he : work Q n ^ 2 ≤ (∫ y, (2*C ν^2/radius n)*Q.u y ∂ray)*Q.I := by
    refine (integral_product_bound (hh.const_mul _) Q.energy
      (work_int Q n).aestronglyMeasurable ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := Q.u_nonneg hy
    have hv := Q.cost_nonneg hy
    refine ⟨mul_nonneg (by positivity) hu,hv,?_⟩
    rw [mul_pow,Q.work_sq,Q.flux_eq hy,← mul_assoc,← mul_assoc,mul_comm (deriv _ y ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (θ_y_square n Q.positive hy) hu) hv
  rw [integral_const_mul,show (∫ y, Q.u y ∂ray) = 1 from Q.mass,mul_one] at he
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => Q.cost_nonneg hy)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  exact he.trans (by field_simp; nlinarith [mul_nonneg (sq_nonneg (C ν)) hi])

theorem work_identity :
    Integrable (fun y => (ν*deriv (θ ν n) y + y*deriv (deriv (θ ν n)) y)*Q.u y) ray ∧
    (∫ y, (ν*deriv (θ ν n) y + y*deriv (deriv (θ ν n)) y)*Q.u y ∂ray) = -work Q n := by
  obtain ⟨K,hK⟩ := θ_second n ν
  have ha := (show Integrable Q.u ray from Q.density).bdd_mul
    (measurable_deriv (θ ν n)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => (θ_bounds n Q.positive hy).1)
  have hb := (show Integrable Q.flux ray from Q.moment).bdd_mul
    (measurable_deriv (deriv (θ ν n))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hK y hy)
  have ht : Integrable (fun y => (ν*deriv (θ ν n) y + y*deriv (deriv (θ ν n)) y)*Q.u y) ray := by
    refine ((ha.const_mul ν).fun_add hb).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Q.flux_eq hy]
    ring
  refine ⟨ht,eq_neg_of_add_eq_zero_left ?_⟩
  rw [work,← integral_add ht (work_int Q n)]
  refine product_zero Q (f := deriv (θ ν n)) (fun _ hy => (θ_bounds n Q.positive hy).1)
    ?_ ?_ (ht.fun_add (work_int Q n))
  · intro a ha b hb
    have hs : ContDiffOn ℝ 1 (deriv (θ ν n)) (uIcc a b) := fun y hy =>
      ((θ_deriv_smooth n ν ((lt_min ha hb).trans_le hy.1).le).of_le (by simp)).contDiffWithinAt
    exact hs.absolutelyContinuousOnInterval
  filter_upwards [Q.flux_derivative,ae_restrict_mem measurableSet_Ioi] with y hd hy
  have hp : 0 < y := hy
  have hg := ((θ_deriv_smooth n ν hp.le).differentiableAt (by simp)).hasDerivAt
  convert hg.mul hd using 1
  rw [Q.flux_eq hp]
  ring

end SmoothCut
end
end LSV.Calibration.CIR
