/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingObservation

/-!
# A strict jump detected by a smooth compact test at time 15/16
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


def independent (ν t : ℝ) (z : ℝ × ℝ) :=
  (base (t,z.1)*testX z.1)*(gamma ν z.2*testY z.2)

theorem independent_eq (ν t : ℝ) :
    (∫ z, independent ν t z ∂volume.prod ray) = reference ν t :=
  integral_prod_mul (fun x => base (t,x)*testX x) (fun y => gamma ν y*testY y)

theorem before (ht' : t ≤ 15/16) (ν : ℝ) : observable ν t test = reference ν t := by
  have he : t ∉ active := fun h => ht'.not_gt h.1
  have hw (x : ℝ) : weight t x = 0 := by simp [weight,average,pulse,he]
  rw [← independent_eq]
  apply integral_congr_ae
  filter_upwards with z
  simp only [joint,Wave.joint,U,ratio,hw,independent,test]
  ring

include hν

theorem layer_far (t : ℝ) (hy : 1/2 ≤ y) : layer ν t y ≤ 1/2 := by
  let δ := width t
  have hd : 0 < δ := (width_small t).1
  have hs : δ ≤ 1/256 := (width_small t).2
  have hi : 256 ≤ δ⁻¹ := by rw [← one_div,le_div_iff₀ hd]; linarith
  let z := (δ⁻¹-1)*y
  have hz : δ⁻¹/4 ≤ exp (z/2) := by
    apply le_trans _ (add_one_le_exp _)
    unfold z
    nlinarith
  have hu : 2*δ⁻¹ ≤ exp z := by
    have hh := pow_le_pow_left₀ (by positivity) hz 2
    rw [sq (exp _),← exp_add,add_halves] at hh
    nlinarith
  have he : δ ≤ δ^ν := by
    simpa using rpow_le_rpow_of_exponent_ge hd (by linarith : δ ≤ 1) hν.2
  change exp (-z)/δ^ν ≤ 1/2
  rw [exp_neg,div_le_iff₀ (by positivity),inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh := mul_le_mul he hu (by positivity) (by positivity)
  rw [mul_left_comm,mul_inv_cancel₀ hd.ne',mul_one] at hh
  linarith

theorem jump_point (ht' : t ∈ Ioo (15/16:ℝ) (31/32)) (x : ℝ) (hy : 0 < y) :
    joint ν t (x,y) * test (x,y) ≤ 255/256 * independent ν t (x,y) := by
  have ha : t ∈ active := ⟨ht'.1,by linarith [ht'.2]⟩
  have hp := time_mem ha
  by_cases hx : testX x = 0
  · simp [test,independent,hx]
  by_cases hz : testY y = 0
  · simp [test,independent,hz]
  have hs : 1/32 ≤ span t := by rw [span,ite_eq_left ha]; linarith [ht'.2]
  have hc : x ∈ core t := by
    have hh : |x| ≤ width t := (testX_support hx).trans (by unfold width; nlinarith)
    exact abs_le.mp hh
  have he : ratio ν t x y ≤ 255/256 := by
    rw [ratio]
    nlinarith [weight_core ha hc,layer_far hν t (testY_support hz).1]
  have hi : 0 ≤ independent ν t (x,y) := mul_nonneg
    (mul_nonneg (base_pos hp.1 _).le (cut_range _).1)
    (mul_nonneg (gamma_pos hν.1 hy).le (cut_range _).1)
  apply le_trans _ (mul_le_mul_of_nonneg_right he hi)
  simp only [joint,Wave.joint,test,U,independent]
  exact le_of_eq (by ring)

theorem after (ht' : t ∈ Ioo (15/16:ℝ) (31/32)) :
    observable ν t test ≤ 255/256 * reference ν t := by
  have hp : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hi : Integrable (independent ν t) (volume.prod ray) :=
    (price_test hp).1.mul_prod (normal_integrable hν.1)
  have hj : Integrable (fun z => joint ν t z * test z) (volume.prod ray) := by
    refine (prob hν hp).density.norm.mono'
      ((joint_meas ν t).mul test.property.1.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs (test _)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    have hx : testX z.1 ∈ Icc (0:ℝ) 1 := cut_range _
    have hy : testY z.2 ∈ Icc (0:ℝ) 1 := cut_range _
    change |testX z.1*testY z.2| ≤ _
    rw [abs_of_nonneg (mul_nonneg hx.1 hy.1)]
    exact (mul_le_of_le_one_left hy.1 hx.2).trans hy.2
  rw [← independent_eq,← integral_const_mul]
  apply integral_mono_ae hj (hi.const_mul _)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hz
  exact jump_point hν ht' z.1 hz

end Coupling

end
end LSV.Calibration.CIR
