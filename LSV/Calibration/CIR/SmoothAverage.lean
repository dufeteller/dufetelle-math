/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothLevels

/-!
# Averages and the scale-by-scale compensation estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}

open Flux (radius radius_pos radius_le radius_limit)

variable (Q : Profile ν) (n : ℕ)


def L := ∫ y, θ ν n y * Q.u y ∂ray
def U := ∫ y, (window n).indicator Q.u y ∂ray

theorem U_int : Integrable ((window n).indicator Q.u) ray :=
  (show Integrable Q.u ray from Q.density).indicator (window_meas _)

theorem U_initial : U Q 0 = 1 := by
  simpa only [U,window,ite_true,indicator_univ] using (show (∫ y, Q.u y ∂ray) = 1 from Q.mass)

theorem U_next : U Q (n+1) = edge Q (radius (n+1)) := by
  simp [U,window,edge]

theorem U_bounds : U Q n ∈ Icc 0 1 := by
  cases n
  · rw [U_initial]; exact ⟨zero_le_one,le_rfl⟩
  rw [U_next]
  exact edge_bounds Q _

theorem U_decrease : U Q (n+1) ≤ U Q n := by
  apply integral_mono_ae (U_int Q (n+1)) (U_int Q n)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases h : y ∈ window (n+1)
  · rw [indicator_of_mem h,indicator_of_mem (window_sub n h)]
  rw [indicator_of_notMem h]
  exact indicator_nonneg (fun _ _ => Q.u_nonneg hy) _

theorem L_int : Integrable (fun y => θ ν n y * Q.u y) ray := by
  have hi : Integrable Q.u ray := Q.density
  refine (hi.const_mul (C ν)).mono' ((meas ν n).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hh := (level_bounds Q.positive n hy).1
  rw [Real.norm_of_nonneg (mul_nonneg hh.1 (Q.u_nonneg hy))]
  exact mul_le_mul_of_nonneg_right hh.2 (Q.u_nonneg hy)

theorem L_next : L Q (n+1) = mass Q (radius (n+1)) := by
  simp [L,θ,mass]

theorem L_bounds : L Q n ∈ Icc 0 (C ν) := by
  have hh : ∀ᵐ y ∂ray, θ ν n y * Q.u y ∈ Icc 0 (C ν * Q.u y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h := (level_bounds Q.positive n hy).1
    exact ⟨mul_nonneg h.1 (Q.u_nonneg hy),mul_le_mul_of_nonneg_right h.2 (Q.u_nonneg hy)⟩
  refine ⟨integral_nonneg_of_ae (hh.mono fun _ hy => hy.1),
    (integral_mono_ae (L_int Q n) ((show Integrable Q.u ray from Q.density).const_mul (C ν))
      (hh.mono fun _ hy => hy.2)).trans_eq ?_⟩
  rw [integral_const_mul,show (∫ y, Q.u y ∂ray) = 1 from Q.mass,mul_one]

theorem L_close :
    |1-L Q n| ≤ C ν * U Q n ∧ 1-U Q n ≤ L Q n := by
  cases n with
  | zero =>
    rw [U_initial,mul_one,sub_self]
    have h := L_bounds Q 0
    exact ⟨abs_le.mpr ⟨by linarith [h.2],by linarith [h.1,one_le ν]⟩,h.1⟩
  | succ n =>
    rw [U_next,L_next]
    exact error_edge Q (radius_pos _)

theorem L_control :
    |1-L Q n|^2 ≤ (C ν^2+2/ν^2)*radius n * (1+Q.I) * U Q n := by
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => Q.cost_nonneg hy)
  have hn := Q.positive
  cases n with
  | zero =>
    have hh := (L_close Q 0).1
    rw [U_initial,mul_one] at hh
    rw [U_initial,mul_one,show radius 0 = 1 by simp [radius],mul_one]
    exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
      ((le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hi)))
  | succ n =>
    rw [U_next,L_next]
    refine (error Q (radius_pos _)).trans ?_
    have hr := radius_pos (n+1)
    have hu := (edge_bounds Q (radius (n+1))).1
    rw [show 2*radius (n+1)/ν^2 = (2/ν^2)*radius (n+1) by ring]
    gcongr <;> linarith [sq_nonneg (C ν)]

end SmoothCut
end
end LSV.Calibration.CIR
