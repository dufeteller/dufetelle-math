/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Profile

/-!
# Two adjacent intervals and the primitive of the compensated mass error
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def bonus (ν : ℝ) := ((2:ℝ)^ν-1)⁻¹

/-- A representative of (2.2). The value at the right endpoint is immaterial. -/
def chi (ν r y : ℝ) := if y ≤ r then 0 else if y ≤ 2*r then 1 + bonus ν else 1

/-- The factor νKᵣ(y)/y^ν multiplying the score flux after integration by parts. -/
def taper (ν r y : ℝ) :=
  if y ≤ r then 1 else if y ≤ 2*r then bonus ν * ((2*r)^ν/y^ν-1) else 0

variable {ν r y : ℝ}

theorem bonus_pos (hν : 0 < ν) : 0 < bonus ν :=
  inv_pos.mpr (sub_pos.mpr (one_lt_rpow (by norm_num) hν))

theorem chi_bounds (hν : 0 < ν) (r y : ℝ) : chi ν r y ∈ Icc 0 (1 + bonus ν) := by
  have := bonus_pos hν
  unfold chi
  split_ifs <;> constructor <;> linarith

theorem taper_bounds (hν : 0 < ν) (hr : 0 < r) (y : ℝ) : taper ν r y ∈ Icc 0 1 := by
  unfold taper
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    split
    next ht =>
      have hy := hr.trans (lt_of_not_ge h)
      have hd : 0 < y^ν := by positivity
      have ha : 1 ≤ (2*r)^ν/y^ν := (one_le_div hd).mpr (rpow_le_rpow hy.le ht hν.le)
      have hb : (2*r)^ν/y^ν ≤ (2:ℝ)^ν := by
        rw [div_le_iff₀ hd,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le (le_of_not_ge h) hν.le) (by positivity)
      refine ⟨mul_nonneg (bonus_pos hν).le (sub_nonneg.mpr ha),?_⟩
      rw [bonus,inv_mul_le_iff₀ (sub_pos.mpr (one_lt_rpow (by norm_num) hν)),mul_one]
      linarith
    exact ⟨le_rfl,zero_le_one⟩

theorem chi_measurable (ν : ℝ) : Measurable (fun z : ℝ × ℝ => chi ν z.1 z.2) := by
  unfold chi
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
      measurable_const measurable_const)

theorem taper_measurable (ν r : ℝ) : Measurable (taper ν r) := by
  unfold taper
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)

namespace Profile
variable (P : Profile ν)

def bridge (r y : ℝ) := bonus ν * ((2*r)^ν * P.f y^2 - P.flux y)

theorem bridge_left (hr : 0 < r) : P.bridge r r = P.flux r := by
  have h := sub_pos.mpr (one_lt_rpow (by norm_num : (1:ℝ) < 2) P.positive)
  unfold bridge bonus flux
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  field_simp

theorem bridge_right (r : ℝ) : P.bridge r (2*r) = 0 := by simp [bridge,flux]

theorem flux_ac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval P.flux a b := by
  have hac := P.ac a ha b hb
  unfold flux
  simpa only [pow_two] using (power_ac ha hb ν).fun_mul (hac.fun_mul hac)

theorem bridge_ac (hr : 0 < r) : AbsolutelyContinuousOnInterval (P.bridge r) r (2*r) := by
  have hf := P.ac r hr (2*r) (by positivity)
  have he : AbsolutelyContinuousOnInterval (fun y => P.f y^2) r (2*r) := by
    simpa only [pow_two] using hf.fun_mul hf
  exact (((he.const_mul ((2*r)^ν)).sub (P.flux_ac hr (by positivity))).const_mul (bonus ν))

def middle (r y : ℝ) := bonus ν*((2*r)^ν*(2*P.f y*P.d y) - (ν*P.u y + P.work y))

theorem bridge_derivative (r : ℝ) :
    ∀ᵐ y ∂ray, HasDerivAt (P.bridge r) (P.middle r y) y := by
  filter_upwards [P.derivative,P.flux_derivative] with y hd he
  have hf : HasDerivAt (fun x => P.f x^2) (2*P.f y*P.d y) y := by
    convert hd.pow 2 using 1
    simp
  exact (((hf.const_mul ((2*r)^ν)).sub he).const_mul (bonus ν))

end Profile

end
end LSV.Calibration.CIR
