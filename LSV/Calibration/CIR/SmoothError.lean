/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothBalance

/-!
# Mass-weighted vertical error for each compensated cutoff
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

variable (Q : Profile ν)


def edge (r : ℝ) := ∫ y, (Iic (2*r)).indicator Q.u y ∂ray

theorem edge_int (r : ℝ) : Integrable ((Iic (2*r)).indicator Q.u) ray :=
  (show Integrable Q.u ray from Q.density).indicator measurableSet_Iic

theorem edge_bounds (r : ℝ) : edge Q r ∈ Icc 0 1 := by
  have hh : ∀ᵐ y ∂ray, (Iic (2*r)).indicator Q.u y ∈ Icc 0 (Q.u y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases h : y ∈ Iic (2*r) <;> simp [h,Q.u_nonneg hy]
  exact ⟨integral_nonneg_of_ae (hh.mono fun _ hy => hy.1),
    (integral_mono_ae (edge_int Q r) (show Integrable Q.u ray from Q.density)
      (hh.mono fun _ h => h.2)).trans_eq Q.mass⟩

theorem error (hr : 0 < r) :
    |1-mass Q r|^2 ≤ 2*r/ν^2 * Q.I * edge Q r := by
  have hn := Q.positive
  have hi : Integrable Q.cost ray := Q.energy
  have hj : (motion Q r)^2 ≤ (∫ y, 2*r*(Iic (2*r)).indicator Q.u y ∂ray)*Q.I := by
    refine (integral_product_bound ((edge_int Q r).const_mul (2*r)) hi
      (motion_int Q hr).aestronglyMeasurable ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := Q.u_nonneg hy
    have hc := Q.cost_nonneg hy
    have hp : 0 < y := hy
    rw [mul_pow,Q.work_sq,Q.flux_eq hp]
    by_cases h : y ≤ 2*r
    · rw [indicator_of_mem (show y ∈ Iic (2*r) from h)]
      have ht := sq_le_sq.mpr ((taper_bounds hr hp).trans_eq abs_one.symm)
      refine ⟨by positivity,hc,?_⟩
      exact (mul_le_of_le_one_left (by positivity) (ht.trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hu) hc)
    have ht := τ_zero ((le_div_iff₀ hr).mpr (le_of_not_ge h))
    simp [taper,ht,h,hc]
  rw [integral_const_mul] at hj
  have he := congrArg (· ^ 2) (identity Q hr)
  simp only [mul_pow,neg_sq] at he
  rw [sq_abs,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold edge
  linarith only [he,hj]

theorem mass_bounds (hr : 0 < r) : mass Q r ∈ Icc 0 (C ν) := by
  have hh : ∀ᵐ y ∂ray, cut ν r y * Q.u y ∈ Icc 0 (C ν * Q.u y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h := (cut_bounds Q.positive hr hy).1
    exact ⟨mul_nonneg h.1 (Q.u_nonneg hy),mul_le_mul_of_nonneg_right h.2 (Q.u_nonneg hy)⟩
  refine ⟨integral_nonneg_of_ae (hh.mono fun _ hy => hy.1),
    (integral_mono_ae (mass_int Q hr) ((show Integrable Q.u ray from Q.density).const_mul (C ν))
      (hh.mono fun _ hy => hy.2)).trans_eq ?_⟩
  rw [integral_const_mul,show (∫ y, Q.u y ∂ray) = 1 from Q.mass,mul_one]

theorem error_edge (hr : 0 < r) :
    |1-mass Q r| ≤ C ν * edge Q r ∧ 1-edge Q r ≤ mass Q r := by
  have hi : Integrable Q.u ray := Q.density
  have he : ∀ᵐ y ∂ray, |Q.u y-cut ν r y*Q.u y| ≤ C ν * (Iic (2*r)).indicator Q.u y ∧
      Q.u y-cut ν r y*Q.u y ≤ (Iic (2*r)).indicator Q.u y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := Q.u_nonneg hy
    by_cases h : y ≤ 2*r
    · rw [indicator_of_mem (show y ∈ Iic (2*r) from h)]
      obtain ⟨hl,hh⟩ := (cut_bounds Q.positive hr hy).1
      refine ⟨abs_le.mpr ⟨?_,?_⟩,sub_le_self _ (mul_nonneg hl hu)⟩ <;>
        nlinarith only [hu,mul_le_mul_of_nonneg_right hh hu,mul_nonneg hl hu,
          mul_le_mul_of_nonneg_right (one_le ν) hu]
    simp [h,cut,far ν ((lt_div_iff₀ hr).mpr (not_le.mp h))]
  have hj : Integrable (fun y => Q.u y-cut ν r y*Q.u y) ray := hi.sub (mass_int Q hr)
  have hu : (∫ y, Q.u y-cut ν r y*Q.u y ∂ray) = 1-mass Q r := by
    rw [integral_sub hi (mass_int Q hr),show (∫ y, Q.u y ∂ray) = 1 from Q.mass]
    rfl
  rw [← hu,sub_le_comm,← hu,edge,← integral_const_mul]
  exact ⟨abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs
    ((edge_int Q r).const_mul (C ν)) (he.mono fun _ h => h.1)),
    integral_mono_ae hj (edge_int Q r) (he.mono fun _ h => h.2)⟩

end SmoothCut
end
end LSV.Calibration.CIR
