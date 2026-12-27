/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Coefficients
import LSV.Calibration.V5.Dissipation

/-!
# Two conditional averages in Lemma 4

The estimates are on an arbitrary fibre. Its reference law is u dy.
The tilted law has density w with respect to the reference law.
-/

open MeasureTheory Real
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r : ℝ} {w ω l H v : Ω → ℝ}

private theorem subquadratic (hr : 1 < r) (hr' : r < 2) (z : ℝ) :
    |z|^r ≤ 1 + z^2 := by
  rcases le_total |z| 1 with h|h
  · exact (Real.rpow_le_one (abs_nonneg _) h (by linarith : 0 ≤ r)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have he := Real.rpow_le_rpow_of_exponent_le h hr'.le
  rw [Real.rpow_two,sq_abs] at he
  exact he.trans (le_add_of_nonneg_left zero_le_one)

private theorem log_small {u : ℝ} (hu : 1 ≤ u) : log u ^ 2 ≤ 4*u := by
  have hp := zero_le_one.trans hu
  have hh := Real.log_le_rpow_div hp (show 0 < (1:ℝ)/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hh
  nlinarith [Real.sq_sqrt hp, Real.log_nonneg hu,Real.sqrt_nonneg u]

theorem log_value (hr : 1 < r) (hr' : r < 2)
    (hv : ∀ᵐ y ∂μ, 0 < v y) (hi : Integrable v μ)
    (hj : Integrable (fun y => (v y)⁻¹) μ) :
    |log (∫ y, v y ∂μ)|^r ≤ 1 + 4*((∫ y, v y ∂μ) + ∫ y, (v y)⁻¹ ∂μ) := by
  have hp := LSV.probability_positive_mean v hi hv
  have hinv := LSV.probability_inverse_mean_le v hi hv hj
  apply (subquadratic hr hr' _).trans
  rcases le_total 1 (∫ y, v y ∂μ) with h|h
  · linarith [log_small h,inv_pos.mpr hp]
  have hh := log_small (one_le_inv₀ hp |>.mpr h)
  rw [log_inv,neg_sq] at hh
  linarith

/-- The derivative E_{wu} l - E_u H. The right side uses precisely
the weighted cost of Lemma 2 and the unweighted score of (50). -/
theorem log_slope (hr : 1 < r) (hr' : r < 2)
    (ho : ∀ᵐ y ∂μ, 0 < ω y ∧ ω y ≤ 1)
    (hw : ∀ᵐ y ∂μ, 0 ≤ w y) (hi : Integrable w μ) (hn : (∫ y, w y ∂μ) = 1)
    (hl : Integrable (fun y => w y * l y) μ)
    (hk : Integrable (fun y => w y * l y^2 / ω y) μ)
    (hh : Integrable H μ) (he : Integrable (fun y => |H y|^r) μ) :
    |(∫ y, w y * l y ∂μ) - ∫ y, H y ∂μ|^r ≤ 2^(r-1) *
      (1 + (∫ y, w y * l y^2 / ω y ∂μ) + ∫ y, |H y|^r ∂μ) := by
  let c := ∫ y, w y * l y ∂μ
  let b := ∫ y, H y ∂μ
  have h : ∀ᵐ y ∂μ, 2*c*(w y*l y) - c^2*w y ≤ w y * l y^2 / ω y := by
    filter_upwards [ho,hw] with y hy hy'
    apply le_trans _ (le_div_self (mul_nonneg hy' (sq_nonneg _)) hy.1 hy.2)
    linarith only [mul_nonneg hy' (sq_nonneg (l y-c))]
  have hh' := integral_mono_ae ((hl.const_mul (2*c)).sub (hi.const_mul (c^2))) hk h
  simp only [Pi.sub_apply] at hh'
  rw [integral_sub (hl.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,hn] at hh'
  change 2*c*c - c^2*1 ≤ _ at hh'
  have hc : |c|^r ≤ 1 + (∫ y, w y*l y^2 / ω y ∂μ) := by
    linarith [subquadratic hr hr' c]
  have hb : |b|^r ≤ ∫ y, |H y|^r ∂μ := by
    have hu := norm_integral_le_integral_norm (μ := μ) H
    simp only [Real.norm_eq_abs] at hu
    exact (rpow_le_rpow (abs_nonneg _) hu (zero_le_one.trans hr.le)).trans
      (LSV.probability_mean_power_le _ _ hr.le (ae_of_all _ fun _ => abs_nonneg _) hh.abs he)
  have hsum : (|c|+|b|)^r ≤ 2^(r-1) * (|c|^r + |b|^r) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨|c|,abs_nonneg _⟩ : NNReal) (⟨|b|,abs_nonneg _⟩ : NNReal) hr.le
  exact (rpow_le_rpow (abs_nonneg _) (abs_sub c b) (zero_le_one.trans hr.le)).trans
    (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add hc hb) (by positivity)))

end
end LSV.Calibration.V5
