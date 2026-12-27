/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MellinBound

/-!
# A first inverse bound independent of the starting distribution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d p : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)


theorem power_tail (hc : 0 < c) (hν : 1 < ν) :
    (∫ s in Ioi (0:ℝ), (1+c*s)^(-ν)) = 1/(c*(ν-1)) := by
  have he : (∫ u in Ioi (0:ℝ), (1+u)^(-ν)) = ∫ y in Ioi (1:ℝ), y^(-ν) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Ioi (1:ℝ)).indicator (fun y => y^(-ν))) 1]
    exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator])
  rw [integral_comp_mul_left_Ioi (fun u : ℝ => (1+u)^(-ν)) 0 hc,
    mul_zero,smul_eq_mul,he,integral_Ioi_rpow_of_lt (by linarith) one_pos,one_rpow]
  have h : 0 < ν-1 := by linarith
  rw [show -ν+1 = -(ν-1) by ring]
  field_simp

include H in
theorem inverse_bound (hν : 1 < ν) : (∫ y, y⁻¹ ∂η) ≤ 1/(c*(ν-1)) := by
  have he := H.mellin_value one_pos hν
  have hi := (mellin_iff one_pos H.positive).mp ((H.inverse_moment zero_le_one).mpr hν)
  simp only [rpow_neg_one,sub_self,rpow_zero,one_mul,Gamma_one,mul_one] at hi he
  have hu := power_tail H.scale hν
  have hf : IntegrableOn (fun s => (1+c*s)^(-ν)) (Ioi (0:ℝ)) := by
    by_contra hn
    rw [integral_undef hn] at hu
    have := H.scale
    have := sub_pos.mpr hν
    exact (by positivity : 0 < 1/(c*(ν-1))).ne hu
  rw [he,← hu]
  exact integral_mono_ae hi hf ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
    (H.bounds hs).2)
end Transition

end
end LSV.Calibration.CIR
