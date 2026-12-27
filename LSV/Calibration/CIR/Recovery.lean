/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootDistance

/-!
# Recover the conditional density without a second moment, Section 7.2
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S R : Slice)

def distance (S R : Slice) := ∫ y, |S.u y-R.u y| ∂ray

theorem distance_nonneg : 0 ≤ S.distance R := integral_nonneg (fun _ => abs_nonneg _)

theorem distance_comm : S.distance R = R.distance S := by
  unfold distance
  exact integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)

theorem distance_le_two : S.distance R ≤ 2 := by
  have hh := integral_mono_ae (S.integrable.sub R.integrable).abs
    (S.integrable.fun_add R.integrable) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      change |S.u y-R.u y| ≤ _
      exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (S.u_pos hy),abs_of_pos (R.u_pos hy)]))
  rw [integral_add S.integrable R.integrable,S.probability,R.probability] at hh
  exact hh.trans (by norm_num)

variable {r : ℝ} (hr : 0 < r) (hm : S.M ≤ R.M)
include hr hm

theorem recover_point {y : ℝ} (hy : 0 < y) :
    S.u y-R.u y ≤ (Iio r).indicator S.u y + S.M/r*S.tiltGap R r y := by
  have hs := S.M_pos
  have ht := R.M_pos
  by_cases h : y < r
  · rw [indicator_of_mem (show y ∈ Iio r from h),tiltGap,
      indicator_of_notMem (show y ∉ Ici r from not_le.mpr h)]
    simp only [mul_zero,add_zero]
    exact sub_le_self _ (R.u_pos hy).le
  have h' := le_of_not_gt h
  rw [indicator_of_notMem (show y ∉ Iio r from h),zero_add,tiltGap,
    indicator_of_mem (show y ∈ Ici r from h')]
  calc
    _ ≤ S.M/y*(S.tilted y-R.tilted y) := by
      unfold tilted
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hm (R.u_pos hy).le]
    _ ≤ S.M/y*|S.tilted y-R.tilted y| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hs.le hr h') (abs_nonneg _)

theorem recover_tilt :
    S.distance R ≤ 2*S.low r + 2*S.M/r * (∫ y, S.tiltGap R r y ∂ray) := by
  let f := (Iio r).indicator S.u
  let g y := S.M/r*S.tiltGap R r y
  have hf : Integrable f ray := S.integrable.indicator measurableSet_Iio
  have hg : Integrable g ray := (S.tiltGap_integrable R r).const_mul _
  have hi := (hf.fun_add hg).const_mul 2
  have hj : Integrable (fun y => S.u y-R.u y) ray := S.integrable.sub R.integrable
  have hh := integral_mono_ae hj.abs (hi.sub hj) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu : S.u y-R.u y ≤ f y+g y := S.recover_point R hr hm hy
    have hv : 0 ≤ f y+g y := by
      have hp := S.M_pos
      have hf' : 0 ≤ f y := by
        by_cases h : y ∈ Iio r
        · exact (S.u_pos hy).le.trans_eq (indicator_of_mem h S.u).symm
        · exact (indicator_of_notMem h S.u).ge
      have hg' : 0 ≤ S.tiltGap R r y := indicator_nonneg (fun _ _ => abs_nonneg _) _
      exact add_nonneg hf' (mul_nonneg (by positivity) hg')
    change |S.u y-R.u y| ≤ 2*(f y+g y)-(S.u y-R.u y)
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  change S.distance R ≤ ∫ y, 2*(f y+g y)-(S.u y-R.u y) ∂ray at hh
  rw [integral_sub hi hj,integral_const_mul,integral_add hf hg,integral_sub S.integrable R.integrable,
    S.probability,R.probability] at hh
  unfold g at hh
  rw [integral_const_mul] at hh
  change _ ≤ 2*(∫ y, f y ∂ray)+_
  exact hh.trans_eq (by ring)

theorem recovery : S.distance R ≤ 2*S.low r + 4*S.M/r*S.rootDistance R r := by
  have := S.M_pos
  exact (S.recover_tilt R hr hm).trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left (S.tiltGap_bound R r)
      (by positivity : 0 ≤ 2*S.M/r)).trans_eq (by ring)) _)

end Slice

end
end LSV.Calibration.CIR
