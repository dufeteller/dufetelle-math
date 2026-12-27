/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerGamma

/-!
# A perturbation with an exactly linear logarithmic mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Layer
variable {ν δ y a b p d c : ℝ}

variable (hν : ν ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) (1/2))


def amp (ν δ : ℝ) := δ^((1-ν)/2)
def size (ν δ : ℝ) := amp ν δ * δ^ν/8
def scale (ν δ : ℝ) := δ^ν*(1-δ)
def mode (ν δ y : ℝ) := shrink δ y - δ^ν*δ
def tilt (ν δ d : ℝ) := (exp d-1)/scale ν δ
def ratio (ν δ d y : ℝ) := 1 + tilt ν δ d * mode ν δ y
def law (ν δ d y : ℝ) := gamma ν y * ratio ν δ d y * exp (-d)

theorem exp_range (h : |d| ≤ 1/8) : exp d ∈ Icc (1/2:ℝ) 2 := by
  have hh := abs_le.mp (abs_exp_sub_one_le (by linarith : |d| ≤ 1))
  constructor <;> linarith [hh.1,hh.2]

include hd
theorem scale_pos (ν : ℝ) : 0 < scale ν δ := by
  exact mul_pos (rpow_pos_of_pos hd.1 _) (by linarith [hd.2])

theorem amp_pos (ν : ℝ) : 0 < amp ν δ := rpow_pos_of_pos hd.1 _
theorem size_pos (ν : ℝ) : 0 < size ν δ :=
  div_pos (mul_pos (amp_pos hd _) (rpow_pos_of_pos hd.1 _)) (by norm_num)

theorem balance (ν : ℝ) : (amp ν δ/δ)^2 * (δ^ν*δ) = 1 := by
  have hh : amp ν δ ^ 2 * δ^ν = δ := by
    rw [amp,← Real.rpow_mul_natCast hd.1.le,← rpow_add hd.1]
    norm_num
  rw [div_pow,div_mul_eq_mul_div,← mul_assoc,hh]
  have := hd.1
  field_simp

theorem size_scale (ν : ℝ) : 4*size ν δ ≤ amp ν δ*scale ν δ := by
  rw [size,scale,← mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left hd.2
    (mul_pos (amp_pos hd ν) (rpow_pos_of_pos hd.1 ν)).le]

include hν
theorem amp_le : amp ν δ ≤ 1 :=
  Real.rpow_le_one hd.1.le (by linarith [hd.2]) (by linarith [hν.2])

theorem small_power : δ^ν ≤ 1 :=
  Real.rpow_le_one hd.1.le (by linarith [hd.2]) hν.1.le

theorem size_le : size ν δ ≤ 1/8 :=
  div_le_div_of_nonneg_right ((mul_le_of_le_one_left
    (rpow_pos_of_pos hd.1 _).le (amp_le hν hd)).trans (small_power hν hd)) (by norm_num)

theorem tilt_le (h : |d| ≤ size ν δ) : |tilt ν δ d| ≤ amp ν δ/2 := by
  rw [tilt,abs_div,abs_of_pos (scale_pos hd _),div_le_iff₀ (scale_pos hd _)]
  have he := abs_exp_sub_one_le (by linarith [size_le hν hd] : |d| ≤ 1)
  linarith [size_scale hd ν]

theorem mode_le (hy : 0 < y) : |mode ν δ y| ≤ 1 := by
  have he := shrink_range ⟨hd.1,show δ ≤ 1 by linarith [hd.2]⟩ hy
  have hh := mul_le_of_le_one_left hd.1.le (small_power hν hd)
  have := mul_pos (rpow_pos_of_pos hd.1 ν) hd.1
  rw [mode,abs_le]
  constructor <;> linarith [he.1,he.2,hd.2]

theorem ratio_range (h : |d| ≤ size ν δ) (hy : 0 < y) :
    ratio ν δ d y ∈ Icc (1/2:ℝ) 2 := by
  have hh : |tilt ν δ d * mode ν δ y| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mode_le hν hd hy)).trans
      ((tilt_le hν hd h).trans (by linarith [amp_le hν hd]))
  unfold ratio
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem law_range (h : |d| ≤ size ν δ) (hy : 0 < y) :
    0 < law ν δ d y ∧ law ν δ d y ≤ 4*gamma ν y := by
  have he := exp_range (by rw [abs_neg]; exact h.trans (size_le hν hd) : |-d| ≤ 1/8)
  have hr := ratio_range hν hd h hy
  have hg := gamma_pos hν.1 hy
  refine ⟨mul_pos (mul_pos hg (by linarith [hr.1])) (exp_pos _),?_⟩
  rw [law,mul_assoc,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hg.le
  exact (mul_le_mul hr.2 he.2 (exp_pos _).le (by norm_num)).trans (by norm_num)

end Layer

end
end LSV.Calibration.CIR
