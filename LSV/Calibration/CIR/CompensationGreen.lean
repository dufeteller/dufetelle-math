/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationSpread

/-!
# The Green kernel identity on the localized price plane
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

variable {g : ℝ → ℝ} (L : Layer T R)

namespace Layer


theorem green_meas : Measurable green := by unfold green; fun_prop
theorem jump_meas : Measurable jump :=
  measurable_const.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)

theorem green_bound (x : ℝ) (hx : |x| ≤ 2*R) : ‖green x‖ ≤ R := by
  rw [green,Real.norm_of_nonneg (by positivity)]
  linarith

theorem jump_bound (x : ℝ) : ‖jump x‖ ≤ 1 := by
  unfold jump
  split_ifs <;> norm_num

theorem identity :
    (∫ z, L.F z*L.convolve green z + L.H z*L.convolve jump z + L.V z*L.U z
      ∂box T R) = 0 := by
  obtain ⟨A,hA⟩ := L.U.bound
  have h₀ := L.average_limit (fun i => (potential_smooth i).continuous.measurable)
    (fun i t ht => (potential_le i t).trans ht) potential_limit
  have h₁ := L.average_limit (fun i => (slope_smooth i).continuous.measurable)
    (fun i x _ => slope_le i x) slope_limit
  let f (i : ℕ) (z : Site) :=
    L.F z*L.convolve (potential i) z + L.H z*L.convolve (slope i) z +
      L.V z*L.convolve (entropyScalarKernel i) z
  have he (i) : (∫ z, f i z ∂box T R) = 0 := by
    simpa only [potential_deriv,slope_deriv] using L.energy (potential_smooth i) (potential_even i)
  have hm (i) : Measurable (f i) :=
    ((L.F.measurable.mul (L.convolve_meas (potential_smooth i).continuous.measurable)).add
      (L.H.measurable.mul (L.convolve_meas (slope_smooth i).continuous.measurable))).add
      (L.V.measurable.mul (L.convolve_meas (entropyScalarKernel_smooth i).continuous.measurable))
  let a := A*(2*R)*(space R).real univ
  let b := A*1*(space R).real univ
  refine tendsto_nhds_unique (f := fun i => ∫ z, f i z ∂box T R) ?_
    ((show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds).congr
      (fun i => (he i).symm))
  refine tendsto_integral_of_dominated_convergence
    (fun z => ‖L.F z‖*a + ‖L.H z‖*b + ‖L.V z‖*|A|)
    (fun i => (hm i).aestronglyMeasurable)
    (((L.F.integrable.norm.mul_const a).fun_add (L.H.integrable.norm.mul_const b)).fun_add
      (L.V.integrable.norm.mul_const |A|)) (fun i => ?_) ?_
  · filter_upwards [L.average_bound hA (g := potential i)
        (fun x hx => (potential_le i x).trans hx),
      L.average_bound hA (g := slope i) (fun x _ => slope_le i x),L.mollify_bound hA i]
      with z h₁ h₂ h₃
    unfold f
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) ?_)
    · rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
  filter_upwards [h₀,h₁,L.mollify_limit] with z h h' h''
  exact ((h.const_mul _).add (h'.const_mul _)).add (h''.const_mul _)

end Layer

end Compensation

end
end LSV.Calibration.CIR
