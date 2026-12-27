/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationIdentity

/-!
# An even smooth potential with second derivative a normalized bump
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

variable {g : ℝ → ℝ} {n : ℕ}


def primitive (g : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, g y
theorem primitive_has (hg : Continuous g) (x : ℝ) : HasDerivAt (primitive g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem primitive_deriv (hg : Continuous g) : deriv (primitive g) = g :=
  funext fun _ => (primitive_has hg _).deriv

theorem primitive_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (primitive g) :=
  contDiff_infty_iff_deriv.mpr ⟨fun _ => (primitive_has hg.continuous _).differentiableAt,
    by rw [primitive_deriv hg.continuous]; exact hg⟩

theorem reflected (g : ℝ → ℝ) (x : ℝ) :
    primitive g (-x) = -primitive (fun y => g (-y)) x := by
  unfold primitive
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]

def slope (n : ℕ) := primitive (entropyScalarKernel n)
def potential (n : ℕ) := primitive (slope n)

theorem slope_smooth (n : ℕ) : ContDiff ℝ ∞ (slope n) :=
  primitive_smooth (entropyScalarKernel_smooth _)

theorem potential_smooth (n : ℕ) : ContDiff ℝ ∞ (potential n) :=
  primitive_smooth (slope_smooth _)

theorem slope_deriv (n : ℕ) : deriv (slope n) = entropyScalarKernel n :=
  primitive_deriv (entropyScalarKernel_smooth _).continuous

theorem potential_deriv (n : ℕ) : deriv (potential n) = slope n :=
  primitive_deriv (slope_smooth _).continuous

theorem slope_odd (n : ℕ) : Function.Odd (slope n) := by
  intro x
  have he : (fun y => entropyScalarKernel n (-y)) = entropyScalarKernel n :=
    funext fun y => (entropyScalarBump n).normed_neg y
  rw [slope,reflected,he]

theorem potential_even (n : ℕ) : Function.Even (potential n) := by
  intro x
  rw [potential,reflected]
  simp only [primitive,slope_odd n _,intervalIntegral.integral_neg,neg_neg]

theorem slope_le (n : ℕ) (x : ℝ) : ‖slope n x‖ ≤ 1 := by
  have hb (z : ℝ) (hz : 0 ≤ z) : ‖slope n z‖ ≤ 1 := by
    rw [slope,primitive,intervalIntegral.integral_of_le hz]
    have hn := entropyScalarKernel_nonnegative n
    rw [Real.norm_of_nonneg (integral_nonneg hn)]
    exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hn)
      ((entropyScalarBump n).integrable_normed (μ := volume))).trans_eq
      (entropyScalarBump n).integral_normed
  rcases le_total 0 x with h|h
  · exact hb _ h
  simpa only [slope_odd n _,norm_neg] using hb (-x) (neg_nonneg.mpr h)

theorem potential_le (n : ℕ) (x : ℝ) : ‖potential n x‖ ≤ |x| := by
  simpa only [potential,primitive,sub_zero,one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (f := slope n) (fun y _ => slope_le n y)

theorem slope_right (n : ℕ) (h : (entropyScalarBump n).rOut ≤ x) : slope n x = 1/2 := by
  have hx := (entropyScalarBump n).rOut_pos.le.trans h
  have he : (∫ y in -x..x, entropyScalarKernel n y) = 1 := by
    rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr hx).trans hx),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (entropyScalarBump n).integral_normed
    intro y hy
    apply Function.notMem_support.mp
    rw [entropyScalarKernel,(entropyScalarBump n).support_normed_eq,Metric.mem_ball,
      dist_zero_right,Real.norm_eq_abs]
    exact fun hh => hy ⟨(neg_le_neg h).trans_lt (abs_lt.mp hh).1,(abs_lt.mp hh).2.le.trans h⟩
  have ha := (entropyScalarKernel_smooth n).continuous
  have hv := intervalIntegral.integral_add_adjacent_intervals
    (ha.intervalIntegrable (μ := volume) (-x) 0) (ha.intervalIntegrable 0 x)
  rw [he,intervalIntegral.integral_symm 0 (-x)] at hv
  change -slope n (-x)+slope n x = 1 at hv
  rw [slope_odd n] at hv
  linarith

end Compensation

end
end LSV.Calibration.CIR
