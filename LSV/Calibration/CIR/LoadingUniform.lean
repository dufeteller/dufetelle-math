/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingInverse

/-!
# Uniform reciprocal moments from a fixed positive initial factor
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


def inverseCeiling (ν p a : ℝ) :=
  ((2/a)^p*(Gamma p+p^p*exp (-p)/(ν-p)))/Gamma p

include H in
theorem deterministic_bound {y a : ℝ} (hy : 0 < y) (hs : ∀ᵐ z ∂μ, z = y)
    (ha : 0 < a) (hle : a ≤ d) (hp : 0 < p) (hν : p < ν) :
    (∫ z, z^(-p) ∂η) ≤ inverseCeiling ν p (y*a) := by
  have he (s : ℝ) (hu : 0 < s) : laplace η s = laplaceKernel c (y*d) ν s := by
    rw [H.transform s hu]
    refine Eq.trans (integral_congr_ae (g := fun _ => laplaceKernel c (y*d) ν s) ?_) ?_
    · exact hs.mono fun _ hz => by rw [hz]
    simp
  have ht := H.mellin_value hp hν
  have hv := (laplace_integral_uniform_bound c (y*d) ν p H.scale (mul_pos hy H.decay) hp hν).2
  have hu : (∫ s, s^(p-1)*laplace η s ∂ray) =
      ∫ s in Ioi (0:ℝ), s^(p-1)*laplaceKernel c (y*d) ν s := by
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hz => by dsimp only;rw [he s hz])
  have hg := Gamma_pos_of_pos hp
  have hd := H.decay
  have hh := sub_pos.mpr hν
  rw [inverseCeiling,le_div_iff₀ hg,ht,hu]
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num)
    (mul_pos hy ha) (mul_le_mul_of_nonneg_left hle hy.le)) hp.le
end Transition

end
end LSV.Calibration.CIR
