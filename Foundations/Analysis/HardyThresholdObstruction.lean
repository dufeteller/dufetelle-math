/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The sharp L² obstruction for the half-Hardy Jacobian. -/

open Real Set MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The power test on the positive half-line, with exponent
-1/2+ε. -/
noncomputable def hardyThresholdPower (ε t : ℝ) : ℝ := t^(-1/2+ε)

/-- The Hardy average acts by a scalar on the power tests. -/
theorem hardyThresholdPower_average {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (∫ u in 0..t, hardyThresholdPower ε u)/t =
      hardyThresholdPower ε t/(1/2+ε) := by
  have hr : -1 < -1/2+ε := by linarith only [hε]
  have he : -1/2+ε+1 = 1/2+ε := by ring
  unfold hardyThresholdPower
  rw [integral_rpow (Or.inl hr),Real.zero_rpow (by linarith only [hr]),sub_zero,
    Real.rpow_add_one ht.ne',he]
  field_simp [ht.ne',show 1/2+ε ≠ 0 by positivity]


/-- The squared L² norm of the power test on the unit time
interval. -/
theorem hardyThresholdPower_integral_sq {ε : ℝ} (hε : 0 < ε) :
    ∫ u in 0..1, (hardyThresholdPower ε u)^2 = (2*ε)⁻¹ := by
  have hr : -1 < -1+2*ε := by linarith only [hε]
  have hEq : ∫ u in 0..1, (hardyThresholdPower ε u)^2 =
      ∫ u in 0..1, u^(-1+2*ε) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : 0 ≤ u := (show u ∈ Icc (0:ℝ) 1 by simpa only [uIcc_of_le zero_le_one] using hu).1
    change (u^(-1/2+ε))^2 = u^(-1+2*ε)
    rw [show -1+2*ε = (-1/2+ε)*2 by ring,Real.rpow_mul hu',Real.rpow_two]
  rw [hEq,integral_rpow (Or.inl hr),show (-1+2*ε)+1 = 2*ε by ring,
    Real.zero_rpow (by positivity),Real.one_rpow,sub_zero,one_div]

/-- The Jacobian one minus half the Hardy average attenuates the
power tests by a scalar tending to zero. -/
theorem hardyThresholdPower_halfHardy_integral_sq {ε : ℝ} (hε : 0 < ε) :
    (∫ u in 0..1, (hardyThresholdPower ε u-(1/2)*((∫ v in 0..u, hardyThresholdPower ε v)/u))^2) =
      (ε/(1/2+ε))^2*(2*ε)⁻¹ := by
  have hEq : (∫ u in 0..1,
      (hardyThresholdPower ε u-(1/2)*((∫ v in 0..u, hardyThresholdPower ε v)/u))^2) =
      ∫ u in 0..1, (ε/(1/2+ε))^2*(hardyThresholdPower ε u)^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [hardyThresholdPower_average hε hu.1]
    field_simp [show 1/2+ε ≠ 0 by positivity]
    ring
  rw [hEq,intervalIntegral.integral_const_mul,hardyThresholdPower_integral_sq hε]

/-- No strictly positive lower stability constant can hold in L²
for the half-Hardy Jacobian, even on this single explicit family of
square-integrable test functions. -/
theorem not_exists_halfHardy_L2_lower_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ε > 0,
      c*(∫ u in 0..1, (hardyThresholdPower ε u)^2) ≤
        ∫ u in 0..1, (hardyThresholdPower ε u-
          (1/2)*((∫ v in 0..u, hardyThresholdPower ε v)/u))^2 := by
  rintro ⟨c,hc,hLower⟩
  let ε := min c 1/8
  have hε : 0 < ε := div_pos (lt_min hc zero_lt_one) (by norm_num)
  have hE₁ : ε ≤ c/8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hE₂ : ε ≤ 1/8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have he : 0 ≤ ε/(1/2+ε) := by positivity
  have hNorm : ε/(1/2+ε) ≤ 2*ε := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg ε]
  have hSmall : (ε/(1/2+ε))^2 < c := by
    have hSq := pow_le_pow_left₀ he hNorm 2
    have hOne : 2*ε ≤ 1 := by linarith only [hE₂]
    have hSq' : (2*ε)^2 ≤ 2*ε :=
      by nlinarith only [mul_le_mul_of_nonneg_right hOne (by positivity : 0 ≤ 2*ε)]
    exact (hSq.trans hSq').trans_lt (by linarith only [hc,hE₁])
  have h := hLower ε hε
  rw [hardyThresholdPower_integral_sq hε,hardyThresholdPower_halfHardy_integral_sq hε] at h
  exact (not_lt_of_ge (le_of_mul_le_mul_right h (by positivity))) hSmall

end DufetelleMath.Analysis
