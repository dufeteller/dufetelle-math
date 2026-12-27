/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingLaw

/-!
# Retained mass of the stationary law and of a much thinner layer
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

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


def error (ν r : ℝ) (z : Pt) := 1 - ∫ y, chi ν r y * U ν z y ∂ray

include hν

theorem retained {f : ℝ → ℝ} (hi : Integrable f ray) (r : ℝ) :
    Integrable (fun y => chi ν r y * f y) ray := by
  refine (hi.norm.const_mul (1+bonus ν)).mono'
    ((((chi_measurable ν).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      hi.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (chi_bounds hν.1 _ _).1]
  exact mul_le_mul_of_nonneg_right (chi_bounds hν.1 r y).2 (norm_nonneg _)

theorem retained_limit :
    Tendsto (fun r => ∫ y, chi ν r y*gamma ν y ∂ray) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hi,hi'⟩ := Layer.mass hν.1
  rw [← hi']
  refine tendsto_integral_filter_of_dominated_convergence (fun y => (1+bonus ν)*‖gamma ν y‖)
    (Eventually.of_forall fun r => (retained hν hi r).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ fun y => ?_)
    (hi.norm.const_mul _) ?_
  · rw [norm_mul,Real.norm_of_nonneg (chi_bounds hν.1 _ _).1]
    exact mul_le_mul_of_nonneg_right (chi_bounds hν.1 r y).2 (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hp))] with r hr
  have hh : r < y/2 := hr
  simp [chi,show ¬y ≤ r by linarith,show ¬y ≤ 2*r by linarith]

theorem retained_thin (hd : 0 < δ) (hr : 0 < r)
    (hs : 2*(1+bonus ν)*δ ≤ r) :
    (∫ y, chi ν r y*thin ν δ y ∂ray) ≤ 1/2 := by
  obtain ⟨hi,hi'⟩ := first hν.1 hd
  have hb := bonus_pos hν.1
  have hh := integral_mono_ae (retained hν (mass hν.1 hd).1 r) (hi.const_mul ((1+bonus ν)/r))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hp := thin_pos hν.1 hd (show 0 < y from hy)
      rw [mul_comm (chi ν r y),mul_comm ((1+bonus ν)/r),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      by_cases hl : y ≤ r
      · rw [chi,ite_eq_left hl]
        have : 0 < y := hy
        positivity
      exact (chi_bounds hν.1 _ _).2.trans (by
        rw [← mul_div_assoc,le_div_iff₀ hr]
        nlinarith [lt_of_not_ge hl]))
  rw [integral_const_mul,hi'] at hh
  apply hh.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  nlinarith only [hs,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd.le hν.2)
    (show 0 ≤ 1+bonus ν by positivity)]

theorem error_core (ht' : t ∈ active) (hx : x ∈ core t)
    (hr : 0 < r) (hs : 2*(1+bonus ν)*width t ≤ r)
    (hg : (∫ y, chi ν r y*gamma ν y ∂ray) ≤ 1+1/512) :
    1/512 ≤ error ν r (t,x) := by
  have hh : (fun y => chi ν r y * U ν (t,x) y) = fun y =>
      (1-weight t x)*(chi ν r y*gamma ν y) +
      weight t x*(chi ν r y*thin ν (width t) y) := by
    funext y
    rw [law_eq]
    ring
  have hd := (width_small t).1
  have ht₀ : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht'.1],ht'.2.le⟩
  have hw := weight_core ht' hx
  have hu := (weight_range ht₀ x).2
  rw [error,hh,integral_add ((retained hν (Layer.mass hν.1).1 _).const_mul _)
    ((retained hν (mass hν.1 hd).1 _).const_mul _),integral_const_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1-weight t x),
    mul_le_mul_of_nonneg_left (retained_thin hν hd hr hs) (by linarith : 0 ≤ weight t x),hw]

end Coupling

end
end LSV.Calibration.CIR
