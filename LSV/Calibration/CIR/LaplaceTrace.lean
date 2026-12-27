/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InverseMoments

/-!
# The trace obstruction at and below the Feller threshold
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)

omit [IsProbabilityMeasure η] in
theorem trace_limit {F : ℝ → ℝ} (hf : Continuous F) (hz : F 0 = 0)
    {A : ℝ} (hb : ∀ y, |F y| ≤ A)
    (hl : ∀ s > 0, laplace η s = ∫ y in Ioi 0, F y * exp (-(y*s))) :
    Tendsto (fun s => s * laplace η s) atTop (𝓝 0) := by
  let G (s y : ℝ) := F (y/s) * exp (-y)
  have he : Tendsto (fun s => ∫ y, G s y ∂ray) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ray)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => A * exp (-y))
      (eventually_of_mem (Ioi_mem_atTop (0:ℝ)) fun s _ => by unfold G; fun_prop)
      (Eventually.of_forall fun s => ae_of_all _ fun y => ?_)
      ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_
    · unfold G
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le
    exact ae_of_all _ fun y => by
      have ht := ((hf.tendsto 0).comp
        ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)).mul_const (exp (-y))
      rw [hz,zero_mul] at ht
      exact ht
  rw [MeasureTheory.integral_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [hl _ hs]
  have hi := integral_comp_mul_right_Ioi (fun y => F y * exp (-(y*s))) 0 (inv_pos.mpr hs)
  rw [zero_mul,inv_inv,smul_eq_mul] at hi
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp [G,div_eq_mul_inv,hs.ne']

omit [IsProbabilityMeasure η] in
include H in
/-- The Laplace lower bound rules out a continuous zero trace also at ν = 1. -/
theorem no_zero_trace (hν : ν ≤ 1) {F : ℝ → ℝ} (hf : Continuous F) (hz : F 0 = 0)
    {A : ℝ} (hb : ∀ y, |F y| ≤ A)
    (hl : ∀ s > 0, laplace η s = ∫ y in Ioi 0, F y * exp (-(y*s))) : False := by
  obtain ⟨B,hB,h⟩ := H.lower_tail
  apply hB.not_ge
  apply ge_of_tendsto (trace_limit hf hz hb hl)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have hp := one_pos.trans_le hs
  calc
    B = s*(B*s^(-1:ℝ)) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ s*(B*s^(-ν)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hs (by linarith)) hB.le) hp.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ hs) hp.le

end Transition

end
end LSV.Calibration.CIR
