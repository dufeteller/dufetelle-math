/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentInverse

/-!
# A positive moment controls the tail contribution to a truncated mass
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (L U θ C)
namespace Truncated
variable {ν b r t x y : ℝ} (Q : Profile ν) (n : ℕ)


def Z (b : ℝ) := C ν + ∫ y, y^b*Q.u y ∂ray

theorem Z_lower (b : ℝ) : C ν ≤ Z Q b := by
  refine le_add_of_nonneg_right (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (rpow_nonneg (show 0 ≤ y from hy.le) _) (Q.u_nonneg hy)

theorem Z_pos (b : ℝ) : 0 < Z Q b := (SmoothCut.pos _).trans_le (Z_lower Q b)

theorem split (hb : 1 < b) (hi : Integrable (fun y => y^b*Q.u y) ray) (ht : 0 < t) :
    Q.M ≤ 3*(radius n+t)*L Q n+(Z Q b)/t^(b-1) := by
  have hh : Integrable Q.flux ray := Q.moment
  have hc := SmoothCut.pos ν
  have hg := (SmoothCut.L_int Q n).const_mul (3*(radius n+t))
  have hr := radius_pos n
  unfold Profile.M
  refine (integral_mono_ae hh (hg.fun_add (hi.div_const (t^(b-1)))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := Q.u_nonneg hy
    have hp : 0 < y := hy
    have h := SmoothCut.level_bounds Q.positive n hp
    have hm := h.1.1
    rw [Q.flux_eq hp]
    rcases le_total y t with he|he
    · have h₁ := (div_le_iff₀ (by positivity : 0 < radius n+y)).mp h.2.2.1
      have h₂ : y ≤ 3*(radius n+t)*θ ν n y := by nlinarith
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h₂ hu).trans (le_add_of_nonneg_right (by positivity))
    have h₁ := rpow_le_rpow ht.le he (sub_pos.mpr hb).le
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    rw [rpow_sub_one hp.ne'] at h₁
    nlinarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp h₁) hu]
  rw [integral_add hg (hi.div_const _),integral_const_mul,integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left hc.le) (by positivity))

theorem estimate_fifty_seven (hb : 1 < b) (hi : Integrable (fun y => y^b*Q.u y) ray) :
    (L Q n)⁻¹ ≤ cost ν*(1+radius n*Q.I) ∧
    Q.M ≤ 3*radius n*L Q n+4*(Z Q b)^(1/b)*(L Q n)^(1-1/b) := by
  have hl := positive Q n
  have hz := Z_pos Q b
  have hp := one_pos.trans hb
  let t := (Z Q b/L Q n)^(1/b)
  have ht : 0 < t := by unfold t; positivity
  have he : t^b = Z Q b/L Q n := by
    unfold t
    rw [← rpow_mul (by positivity),one_div_mul_cancel hp.ne',rpow_one]
  have ha : Z Q b/t^(b-1) = t*L Q n := by
    rw [rpow_sub_one ht.ne',he]
    field_simp
  have hh := split Q n hb hi ht
  rw [ha] at hh
  have hv : (Z Q b)^(1/b)*(L Q n)^(1-1/b) = t*L Q n := by
    unfold t
    rw [div_rpow hz.le hl.le,rpow_sub hl,rpow_one]
    ring
  refine ⟨inverse Q n,hh.trans_eq ?_⟩
  rw [mul_assoc (4:ℝ),hv]
  ring

end Truncated
end
end LSV.Calibration.CIR
