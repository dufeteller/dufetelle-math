/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingBox

/-!
# Compensated mass and its integrated square on the fixed strip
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


def massCost (ν r : ℝ) := ∫ z, base z * error ν r z ^ 2 ∂area

def low (ν s : ℝ) (z : Pt) := ∫ y in Iio s, U ν z y ∂ray

theorem error_meas (ν r : ℝ) : Measurable (error ν r) := by
  have hm : Measurable (fun z : Pt × ℝ => chi ν r z.2 * U ν z.1 z.2) :=
    ((chi_measurable ν).comp (measurable_const.prodMk measurable_snd)).mul (U_meas ν)
  exact measurable_const.sub (hm.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable

include hν
theorem error_range (ht : t ∈ Icc (0:ℝ) 1) (r x : ℝ) :
    error ν r (t,x) ∈ Icc (-bonus ν) 1 := by
  obtain ⟨hi,hi'⟩ := normalized hν t x
  have hu := integral_mono_ae (retained hν hi r) (hi.const_mul (1+bonus ν)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_le_mul_of_nonneg_right (chi_bounds hν.1 r y).2 (U_pos hν ht x hy).le)
  rw [integral_const_mul,hi',mul_one] at hu
  exact ⟨by unfold error; linarith,sub_le_self _ (integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy =>
      mul_nonneg (chi_bounds hν.1 _ _).1 (U_pos hν ht x hy).le))⟩

theorem error_low (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 < r) (x : ℝ) :
    error ν r (t,x) ≤ low ν (2*r) (t,x) := by
  obtain ⟨hi,hi'⟩ := normalized hν t x
  have hj := retained hν hi r
  rw [error,← hi',← integral_sub hi hj,low,← integral_indicator measurableSet_Iio]
  refine integral_mono_ae (hi.sub hj) (hi.indicator measurableSet_Iio) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := U_pos hν ht x hy
  by_cases hh : y < 2*r
  · rw [indicator_of_mem (show y ∈ Iio (2*r) from hh)]
    exact sub_le_self _ (mul_nonneg (chi_bounds hν.1 _ _).1 hp.le)
  rw [indicator_of_notMem (show y ∉ Iio (2*r) from hh),sub_nonpos]
  apply le_mul_of_one_le_left hp.le
  unfold chi
  split_ifs <;> linarith [bonus_pos hν.1]

theorem error_integrable (r : ℝ) :
    Integrable (fun z => base z * error ν r z ^ 2) area := by
  refine (integrable_const ((1+bonus ν)^2)).mono'
    (Wave.base_meas.mul ((error_meas ν r).pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem compact.measurableSet] with z hz
  have ht := (on_strip hz).1
  have hp : 0 < base z := base_pos ht.1 _
  have he := error_range hν ht r z.2
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (sq_nonneg _) (gaussian_le ht.1 z.2)).trans
    (sq_le_sq' (by linarith [he.1]) (by linarith [he.2,bonus_pos hν.1]))

theorem lower_cost (hd : small d) (hb : 0 < b) (hB : ∀ z ∈ strip, b ≤ base z)
    (he : ∀ z ∈ rect d, 1/512 ≤ error ν r z) :
    2*d^3*(b*(1/512)^2) ≤ massCost ν r := by
  have hi : IntegrableOn (fun z => base z*error ν r z^2) strip := error_integrable hν r
  have hu := setIntegral_mono_set hi (by
    filter_upwards [ae_restrict_mem compact.measurableSet] with z hz
    exact mul_nonneg (base_pos (on_strip hz).1.1 z.2).le (sq_nonneg _))
    (ae_of_all _ fun _ h => substrip hd h)
  have : IsFiniteMeasure (volume.restrict (rect d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact d).measure_lt_top⟩
  have hh := integral_mono_ae (integrable_const (b*(1/512)^2)) (hi.mono_set (substrip hd)) (by
    filter_upwards [ae_restrict_mem (rect_compact d).measurableSet] with z hz
    exact mul_le_mul (hB z (substrip hd hz)) (pow_le_pow_left₀ (by norm_num)
      (he z hz) 2) (sq_nonneg _) (hb.trans_le (hB z (substrip hd hz))).le)
  rw [setIntegral_const,rect_volume hd,smul_eq_mul] at hh
  exact hh.trans hu

end Coupling

end
end LSV.Calibration.CIR
