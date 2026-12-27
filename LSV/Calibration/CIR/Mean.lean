/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EntropyFloor
import LSV.Calibration.CIR.Tangent

/-!
# First moment and size-biased conditional probability
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open scoped BoundedContinuousFunction

def M (w : Inputs ι) := ∫ y, (A.slice w).u y * y ∂ray

theorem M_integrable (w : Inputs ι) :
    Integrable (fun y => (A.slice w).u y * y) ray := by
  refine ((A.potential_integrable w).mul_const 2).mono'
    ((A.slice w).integrable.aestronglyMeasurable.mul aestronglyMeasurable_id) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  have hp := (A.slice w).u_pos hy
  rw [Real.norm_of_nonneg (mul_pos hp hy).le,mul_assoc,div_mul_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_left (by linarith [A.U.growth y hy.le]) hp.le

theorem M_pos (w : Inputs ι) : 0 < A.M w :=
  Slice.positive_integral (A.M_integrable w) fun _ hy => mul_pos ((A.slice w).u_pos hy) hy

theorem M_continuous : Continuous A.M := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply (A.variation w).mean (fun _ y => y) (fun _ => measurable_id)
    (fun _ _ => continuousAt_const) (B := 1)
  exact fun _ y hy => by rw [abs_of_pos hy,one_mul]; linarith

theorem cap_bound (R : ℝ) :
    ∃ B : ℝ, ∀ v, ‖v‖ ≤ R → A.cap v ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ι → ℝ) R).exists_bound_of_continuousOn
    A.cap_continuous.continuousOn
  exact ⟨B,fun v hv => (le_abs_self _).trans (hB v (by simpa using hv))⟩

theorem psi_lower (T R : ℝ) :
    ∃ D : ℝ, ∀ w : Inputs ι, w.1.val ≤ T → ‖w.2.1‖ ≤ R → D ≤ (A.slice w).psi := by
  obtain ⟨K,hK⟩ := A.cap_bound R
  obtain ⟨C,hC,h⟩ := A.U.mode.interval_floor A.P.ν one_pos one_lt_two
  obtain ⟨U,hU⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (A.U.continuous.mono (fun _ hy => one_pos.le.trans hy.1))
  refine ⟨-K-U-T*C,fun w ht hv => (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right ht hC)).trans
    (h (A.slice w) rfl rfl _ (fun y hy => ?_))⟩
  apply sub_le_sub
  · exact neg_le.mp ((neg_le_abs _).trans ((A.bound ..).trans (hK _ hv)))
  exact (le_abs_self _).trans (hU _ (Ioo_subset_Icc_self hy))

theorem M_bound (T R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Inputs ι, w.1.val ≤ T → ‖w.2.1‖ ≤ R → A.M w ≤ D := by
  obtain ⟨B,hb⟩ := A.cap_bound R
  obtain ⟨K,hk⟩ := A.psi_lower T R
  let D := 2 * (B-K+∫ y, majorant A.P.ν T y ∂ray)
  refine ⟨|D|+1,by positivity,fun w ht hv => ?_⟩
  have hm : A.M w ≤ 2 * A.potential w := by
    rw [M,potential,← integral_const_mul]
    apply integral_mono_ae (A.M_integrable w) ((A.potential_integrable w).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    rw [mul_left_comm, mul_div_cancel₀ _ two_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [A.U.growth y hy.le]) ((A.slice w).u_pos hy).le
  have h : A.M w ≤ D := hm.trans (mul_le_mul_of_nonneg_left
    ((A.potential_bound w ht).trans (add_le_add (sub_le_sub (hb _ hv) (hk w ht hv)) le_rfl))
      two_pos.le)
  linarith [le_abs_self D]

end Stage

end
end LSV.Calibration.CIR
