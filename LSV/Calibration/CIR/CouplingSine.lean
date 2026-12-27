/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingSignal

/-!
# A zero-boundary primitive and a lower bound for the mean square
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)

variable (hd : small d) (hu : t ∈ dates d)


def primitive (d t x : ℝ) :=
  span t^3 * (cos (d^2 / span t^3) - cos (x / span t^3))

theorem primitive_left (d t : ℝ) : primitive d t (-(d^2)) = 0 := by
  simp [primitive,neg_div,cos_neg]
theorem primitive_right (d t : ℝ) : primitive d t (d^2) = 0 := by simp [primitive]

theorem primitive_deriv (d t x : ℝ) : HasDerivAt (primitive d t) (sine t x) x := by
  have hh := ((((hasDerivAt_id' x).div_const (span t^3)).cos).const_sub
    (cos (d^2 / span t^3))).const_mul (span t^3)
  convert hh using 1 <;> try rfl
  have := (span_fine t).1
  unfold sine
  field_simp

theorem sine_cont (t : ℝ) : Continuous (sine t) := by unfold sine; fun_prop

theorem segment_order (d : ℝ) : -(d^2) ≤ d^2 := by nlinarith

theorem zero_sine (d t : ℝ) : (∫ x in segment d, sine t x) = 0 := by
  rw [segment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (segment_order d),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive d t)
      (fun x _ => primitive_deriv d t x) ((sine_cont t).intervalIntegrable _ _),
    primitive_right,primitive_left,sub_self]

theorem square_deriv (t x : ℝ) :
    HasDerivAt (fun z => z/2 - span t^3/4 * sin (2*(z/span t^3))) (sine t x ^ 2) x := by
  have hh := ((hasDerivAt_id' x).div_const 2).sub
    (((((hasDerivAt_id' x).div_const (span t^3)).const_mul 2).sin).const_mul (span t^3/4))
  convert hh using 1
  have := (span_fine t).1
  simp only [sine,Real.cos_two_mul']
  field_simp
  nlinarith [sin_sq_add_cos_sq (x/span t^3)]

include hd hu

theorem span_cube : span t^3 ≤ 8*d^3 := by
  have hh := pow_le_pow_left₀ (span_fine t).1.le (active_dates hd hu).2.2 3
  linarith

theorem primitive_bound (x : ℝ) : |primitive d t x| ≤ 16*d^3 := by
  rw [primitive,abs_mul,abs_of_pos (pow_pos (span_fine t).1 _)]
  have he := (abs_sub (cos (d^2/span t^3)) (cos (x/span t^3))).trans
    (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))
  exact (mul_le_mul (span_cube hd hu) he (abs_nonneg _)
    (by have := hd.1; positivity)).trans (by ring_nf; exact le_rfl)

theorem square_lower : d^2/2 ≤ ∫ x in segment d, sine t x ^ 2 := by
  rw [segment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (segment_order d),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => square_deriv t x)
      (((sine_cont t).pow 2).intervalIntegrable _ _)]
  have hp := pow_pos (span_fine t).1 3
  have hh : span t^3 ≤ d^2 := (span_cube hd hu).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hd.2.le (sq_nonneg d)])
  nlinarith only [hh,mul_le_mul_of_nonneg_left (sin_le_one (2*(d^2/span t^3))) hp.le,
    mul_le_mul_of_nonneg_left (neg_one_le_sin (2*(-(d^2)/span t^3))) hp.le]

end Coupling

end
end LSV.Calibration.CIR
