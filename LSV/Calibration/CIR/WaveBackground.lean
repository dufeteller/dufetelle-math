/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveAction

/-!
# Subtracting the smooth Gaussian inside the test box
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {φ : Field}


theorem base_parts (h : Probe φ) :
    action base φ = -(∫ z in box, dt base z*φ z) := by
  erw [action,swap (base_cont.mul h.dt_cont.continuousOn),
    swap (dt_cont.mul h.smooth.continuous.continuousOn),← integral_neg]
  simp only [Pi.mul_apply]
  refine setIntegral_congr_fun isCompact_Icc.measurableSet fun x hx => ?_
  have hd : ContinuousOn (fun t => dt base (t,x)) times :=
    dt_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)
  have he : Continuous (fun t => dt φ (t,x)) :=
    h.dt_cont.comp (continuous_id.prodMk continuous_const)
  have hl : (1/4:ℝ) ≤ 3/4 := by norm_num
  have hb (t : ℝ) (ht : t ∈ uIcc (1/4:ℝ) (3/4)) :
      HasDerivAt (fun v => base (v,x)) (dt base (t,x)) t := by
    rw [uIcc_of_le hl] at ht
    exact has_dt (z := (t,x)) (base_smooth (by dsimp; linarith [ht.1]))
  have hh (t : ℝ) : HasDerivAt (fun v => φ (v,x)) (dt φ (t,x)) t :=
    has_dt (z := (t,x)) h.smooth.contDiffAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul hb
    (fun t _ => hh t)
    (hd.intervalIntegrable_of_Icc hl) (he.intervalIntegrable _ _)
  rw [h.left,h.right,mul_zero,mul_zero,sub_zero,zero_sub] at hi
  rw [times,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hl,← intervalIntegral.integral_of_le hl]
  exact hi

theorem base_order : OrderZero base := by
  refine ⟨∫ z in box, |dt base z|,fun φ h => ?_⟩
  rw [base_parts h,abs_neg,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (dt_cont.abs.integrableOn_compact compact)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.bound _)

theorem order_perturbation (hf : Continuous f) (ha : 0 < a) (hh : OrderZero (density f a)) :
    OrderZero f := by
  obtain ⟨B,hB⟩ := base_order
  obtain ⟨C,hC⟩ := hh
  refine ⟨(C+B)/a,fun φ h => ?_⟩
  have he : action (density f a) φ - action base φ = a*action f φ := by
    unfold action density
    simp_rw [add_mul,mul_assoc]
    have hi := (base_cont.mul h.dt_cont.continuousOn).integrableOn_compact (μ := volume) compact
    have hj := (hf.mul h.dt_cont).continuousOn.integrableOn_compact (μ := volume) compact
    erw [integral_add hi (hj.const_mul a),integral_const_mul,add_sub_cancel_left]
    rfl
  rw [le_div_iff₀ ha,mul_comm,← abs_of_pos ha,← abs_mul,← he]
  exact (abs_sub _ _).trans (add_le_add (hC φ h) (hB φ h))

end Wave
end
end LSV.Calibration.CIR
