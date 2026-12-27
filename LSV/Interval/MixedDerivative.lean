/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.RootRawGradientBudget

/-!
# From a root derivative to the mixed norm of a density derivative

Recovering a root derivative from its product by a power of the
density can lose information on the zero set. The one-sided bound
is enough and does not divide by the density there.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {r : ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ]

theorem root_recovery (hr : 1 < r) {p : ℝ} (hp : 0 ≤ p) (g : ℝ) :
    |rootGradient (1/r) p (r * (p^(1/r))^(r-1) * g)|^r ≤ |g|^r := by
  have hr' := zero_lt_one.trans hr
  rcases hp.eq_or_lt with he|h
  · rw [← he,Real.zero_rpow (by positivity : 1/r ≠ 0),
      Real.zero_rpow (sub_pos.mpr hr).ne']
    simp only [rootGradient,mul_zero,zero_mul,abs_zero,Real.zero_rpow hr'.ne']
    exact rpow_nonneg (abs_nonneg _) _
  have hid : 1/r - 1 + (1/r)*(r-1) = 0 := by field_simp; ring
  have he : rootGradient (1/r) p (r * (p^(1/r))^(r-1) * g) = g := by
    unfold rootGradient
    rw [← Real.rpow_mul h.le]
    calc
      _ = ((1/r)*r)*(p^(1/r-1) * p^((1/r)*(r-1))) * g := by ring
      _ = _ := by rw [← Real.rpow_add h,hid,Real.rpow_zero,one_div_mul_cancel hr'.ne',
        one_mul,one_mul]
  exact le_of_eq (by rw [he])

theorem mixed_derivative (hr : 1 < r) {p G : ℝ × (ℝ × ℝ) → ℝ}
    (hp : Integrable p (κ.prod volume)) (hp0 : ∀ w, 0 ≤ p w)
    (hmass : ∀ᵐ t ∂κ, (∫ z, p (t,z)) = 1)
    (hg : Integrable (fun w => |G w|^r) (κ.prod volume))
    (hD : Integrable (fun w => r * (p w ^ (1/r)) ^ (r-1) * G w) (κ.prod volume)) :
    MemLp (fun t => ∫ z, |r * (p (t,z) ^ (1/r)) ^ (r-1) * G (t,z)|)
      (ENNReal.ofReal r) κ := by
  let D := fun w => r * (p w ^ (1/r)) ^ (r-1) * G w
  have hr' := zero_lt_one.trans hr
  have hz : ∀ᵐ w ∂κ.prod volume, p w = 0 → D w = 0 := by
    refine ae_of_all _ fun w hw => ?_
    simp only [D,mul_zero,zero_mul,hw,Real.zero_rpow (by positivity : 1/r ≠ 0),Real.zero_rpow (sub_pos.mpr hr).ne']
  have hi : Integrable (fun w => |rootGradient (1/r) (p w) (D w)|^r) (κ.prod volume) := by
    have hm : AEMeasurable (fun w => rootGradient (1/r) (p w) (D w)) (κ.prod volume) :=
      (aemeasurable_const.mul (hp.aemeasurable.pow_const (1/r-1))).mul hD.aemeasurable
    exact hg.mono_nonneg (hm.norm.pow_const r).aestronglyMeasurable
      (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)
      (ae_of_all _ fun w => root_recovery hr (hp0 w) _)
  have he := (raw_gradient_mixed_time_budget κ volume p D r hr hp (ae_of_all _ hp0)
    hmass hD hz hi).1
  apply memLp_of_integrable_abs_rpow _ _ hr' hD.abs.integral_prod_left.aestronglyMeasurable
  simpa only [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] using he

end
end LSV.Interval
