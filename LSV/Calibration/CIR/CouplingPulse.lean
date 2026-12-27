/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Real.Pi.Bounds
import LSV.Calibration.CIR.CouplingGamma

/-!
# A shrinking price interval with an oscillation on a finer spatial scale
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

open scoped Classical

def active := Ioo (15/16:ℝ) 1
def span (t : ℝ) := if t ∈ active then 1-t else 1/16
def width (t : ℝ) := span t ^ 2
def core (t : ℝ) := Icc (-width t) (width t)
def band (t : ℝ) := Icc (-(2*width t)) (2*width t)
def sine (t x : ℝ) := sin (x / span t ^ 3)
def mask (t x : ℝ) := cut (x / (2*width t))
def pulse (t x : ℝ) := if t ∈ active then mask t x ^ 2 * (2+sine t x) else 0

theorem span_fine (t : ℝ) : Wave.Fine (span t) := by
  by_cases ht : t ∈ active
  · rw [span,ite_eq_left ht]
    exact ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩
  rw [span,ite_eq_right ht]
  exact ⟨by norm_num,le_rfl⟩

theorem width_small (t : ℝ) : width t ∈ Ioc (0:ℝ) (1/256) :=
  ⟨pow_pos (span_fine t).1 _,(pow_le_pow_left₀ (span_fine t).1.le (span_fine t).2 2).trans
    (by norm_num)⟩

theorem span_meas : Measurable span :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
theorem width_meas : Measurable width := span_meas.pow_const _
theorem pulse_meas : Measurable (fun z : Pt => pulse z.1 z.2) := by
  have hh := span_meas
  have hw := width_meas
  have hc := Wave.cut_smooth.continuous.measurable
  unfold pulse mask sine
  exact Measurable.ite (measurable_fst measurableSet_Ioo) (by fun_prop) measurable_const

theorem pulse_pos (t x : ℝ) : 0 ≤ pulse t x := by
  unfold pulse sine
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (by linarith [neg_one_le_sin (x/span t^3)])
  exact le_rfl

theorem pulse_le (t x : ℝ) : pulse t x ≤ 3 := by
  unfold pulse
  split
  · have hh : mask t x ∈ Icc (0:ℝ) 1 := cut_range _
    have hu := abs_le.mp (show |sine t x| ≤ 1 from abs_sin_le_one _)
    exact (mul_le_of_le_one_left (by linarith [hu.1]) (by nlinarith [hh.1,hh.2])).trans
      (by linarith [hu.2])
  norm_num

theorem pulse_zero (hx : x ∉ band t) : pulse t x = 0 := by
  have hw := (width_small t).1
  have he : mask t x = 0 := by
    refine image_eq_zero_of_notMem_tsupport (f := cut) fun h => hx ?_
    have hh := abs_le.mpr (Wave.cut_support h)
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*width t),div_le_iff₀ (by positivity),one_mul] at hh
    exact abs_le.mp hh
  simp [pulse,he]

theorem pulse_core (ht : t ∈ active) (hx : x ∈ core t) :
    pulse t x = 2+sine t x := by
  have hw := (width_small t).1
  have he : mask t x = 1 := by
    apply Wave.cut_one
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*width t),div_le_iff₀ (by positivity)]
    linarith [abs_le.mpr hx]
  simp [pulse,ht,he]

theorem pulse_cont (t : ℝ) : Continuous (pulse t) := by
  have := Wave.cut_smooth.continuous
  unfold pulse mask sine
  split_ifs <;> fun_prop

theorem gaussian_le (ht : 0 ≤ t) (x : ℝ) : base (t,x) ≤ 1 := by
  unfold Wave.base
  dsimp only
  apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
  apply inv_le_one_of_one_le₀
  apply Real.one_le_sqrt.mpr
  nlinarith [Real.pi_gt_three]

theorem gaussian_prob (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => base (t,x)) ∧ (∫ x, base (t,x)) = 1 := by
  obtain ⟨Q,_,hQ⟩ := Wave.reference
  have hh : (∫ x, base (t,x)) = 1 := by simpa using ((hQ _ ht).integral fun _ => 1).symm
  exact ⟨.of_integral_ne_zero (hh.symm ▸ one_ne_zero),hh⟩

end Coupling

end
end LSV.Calibration.CIR
