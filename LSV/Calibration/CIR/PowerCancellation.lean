/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Cutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact cancellation of the leading power in the boundary profile
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


variable {ν r : ℝ}

def leading (ν r : ℝ) := (Iic r).indicator (fun y : ℝ => y^(ν-1))

theorem leading_integral (hν : 0 < ν) (hr : 0 < r) :
    Integrable (leading ν r) ray ∧ (∫ y, leading ν r y ∂ray) = r^ν/ν := by
  have hh : -1 < ν-1 := by linarith
  constructor
  · rw [leading,integrable_indicator_iff measurableSet_Iic,IntegrableOn,ray,
      Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hh)
  rw [leading,integral_indicator measurableSet_Iic,ray,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi,← intervalIntegral.integral_of_le hr.le,integral_rpow (Or.inl hh),
    sub_add_cancel,Real.zero_rpow hν.ne',sub_zero]

theorem power_cancellation (hν : 0 < ν) (hr : 0 < r) :
    Integrable (fun y => (1-chi ν r y)*y^(ν-1)) ray ∧
    (∫ y, (1-chi ν r y)*y^(ν-1) ∂ray) = 0 := by
  have he : (fun y => (1-chi ν r y)*y^(ν-1)) =
      fun y => (1+bonus ν)*leading ν r y - bonus ν*leading ν (2*r) y := by
    funext y
    by_cases h : y ≤ r
    · simp [chi,leading,h,show y ≤ 2*r by linarith]; ring
    by_cases hy : y ≤ 2*r
    · simp [chi,leading,h,hy]
    simp [chi,leading,h,hy]
  obtain ⟨hi,ha⟩ := leading_integral hν hr
  obtain ⟨hj,hb⟩ := leading_integral hν (show 0 < 2*r by positivity)
  rw [he,integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,ha,hb,Real.mul_rpow (by norm_num) hr.le]
  refine ⟨(hi.const_mul _).sub (hj.const_mul _),?_⟩
  have hh := sub_pos.mpr (one_lt_rpow (by norm_num : (1:ℝ) < 2) hν)
  unfold bonus
  field_simp
  ring

end
end LSV.Calibration.CIR
