/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Transition

/-!
# Inverse moments via the Mellin integral of the Laplace transform
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation

theorem laplace_measurable (η : Measure ℝ) [IsProbabilityMeasure η] : Measurable (laplace η) :=
  (show Measurable (fun z : ℝ × ℝ => exp (-(z.2*z.1))) by fun_prop).stronglyMeasurable.integral_prod_right'
    (ν := η) |>.measurable

theorem mellin_iff {p : ℝ} (hp : 0 < p) {η : Measure ℝ} [IsProbabilityMeasure η]
    (hy : ∀ᵐ y ∂η, 0 < y) :
    Integrable (fun y => y^(-p)) η ↔ Integrable (fun s => s^(p-1)*laplace η s) ray := by
  let F (z : ℝ × ℝ) := z.2^(p-1)*exp (-(z.1*z.2))
  have hm : Measurable F := by unfold F; fun_prop
  have ha : ∀ᵐ y ∂η, Integrable (fun s => F (y,s)) ray := by
    filter_upwards [hy] with y h
    exact gamma_scaled_integrable _ _ hp h
  have hb : ∀ᵐ s ∂ray, Integrable (fun y => F (y,s)) η := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    exact (Transition.integrable_exp (hy.mono fun _ h => h.le) (le_of_lt h)).const_mul (s^(p-1))
  have hx : (fun y => ∫ s, ‖F (y,s)‖ ∂ray) =ᵐ[η] fun y => y^(-p)*Gamma p := by
    filter_upwards [hy] with y h
    rw [rpow_neg h.le,← inv_rpow h.le,← one_div,← integral_rpow_mul_exp_neg_mul_Ioi hp h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    exact Real.norm_of_nonneg (by dsimp only [F]; positivity)
  have hz : (fun s => ∫ y, ‖F (y,s)‖ ∂η) =ᵐ[ray] fun s => s^(p-1)*laplace η s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    unfold laplace
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (by
      dsimp only [F]; positivity))
  have h := (integrable_prod_iff (μ := η) (ν := ray) hm.aestronglyMeasurable).symm.trans
    (integrable_prod_iff' hm.aestronglyMeasurable)
  rw [and_iff_right ha,and_iff_right hb,integrable_congr hx,integrable_congr hz] at h
  refine Iff.trans ⟨fun hi => hi.mul_const _,fun hi => ?_⟩ h
  simpa only [mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne'] using hi.div_const (Gamma p)


end
end LSV.Calibration.CIR
