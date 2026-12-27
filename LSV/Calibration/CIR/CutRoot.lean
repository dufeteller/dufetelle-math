/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EnergyOnStrip
import LSV.Calibration.CIR.EdgeLimit

/-!
# Compensated approximation of the inverse square root of the mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}


def multiplier (P : Parameters) (r y : ℝ) := chi P.ν r y / y

theorem multiplier_measurable (P : Parameters) (r : ℝ) : Measurable (multiplier P r) :=
  ((chi_measurable P.ν).comp (measurable_const.prodMk measurable_id)).div measurable_id

theorem multiplier_bounds (P : Parameters) (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    multiplier P r y ∈ Icc 0 ((1+bonus P.ν)/r) := by
  have hb := bonus_pos P.positive
  obtain ⟨hl,hu⟩ := chi_bounds P.positive r y
  refine ⟨div_nonneg hl hy.le,?_⟩
  rcases le_or_gt y r with hh|hh
  · simp only [multiplier,chi,hh,ite_true,zero_div]; positivity
  exact div_le_div₀ (by positivity) hu hr hh.le

def cut (L : F.Limit) (r : ℝ) (z : ℝ × ℝ) :=
  √(∫ y, multiplier P r y * L.root .price (z,y)^2 ∂ray)

def residual (L : F.Limit) (r : ℝ) (z : ℝ × ℝ) :=
  1 - ∫ y, chi P.ν r y * L.conditional (z,y) ∂ray

def defect (L : F.Limit) (r : ℝ) (z : ℝ × ℝ) :=
  ((√(mean L.p z))⁻¹ - L.cut r z)^2

def lossDensity (L : F.Limit) (r : ℝ) (z : ℝ × ℝ) :=
  L.defect r z * (F.q.q z * mean L.p z)

theorem cut_measurable (r : ℝ) : Measurable (L.cut r) :=
  (((multiplier_measurable P r).comp measurable_snd |>.mul
    ((L.root_measurable .price).pow_const 2)).stronglyMeasurable.integral_prod_right'
      (ν := ray)).measurable.sqrt

theorem residual_measurable (r : ℝ) : Measurable (L.residual r) :=
  measurable_const.sub ((((chi_measurable P.ν).comp (measurable_const.prodMk measurable_snd)).mul
    L.conditional_measurable).stronglyMeasurable.integral_prod_right' (ν := ray)).measurable

theorem defect_measurable (r : ℝ) : Measurable (L.defect r) :=
  (((mean_measurable L.measurable).sqrt.inv).sub (L.cut_measurable r)).pow_const 2

theorem lossDensity_measurable (r : ℝ) : Measurable (L.lossDensity r) :=
  (L.defect_measurable r).mul (F.q.measurable.mul (mean_measurable L.measurable))

variable {L}
theorem Fibre.cut_integrable (h : L.Fibre z) (hr : 0 < r) :
    Integrable (fun y => multiplier P r y * L.root .price (z,y)^2) ray := by
  refine (h.biased.1.const_mul ((1+bonus P.ν)/r)).mono'
    ((multiplier_measurable P r).aestronglyMeasurable.mul h.biased.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  obtain ⟨hl,hu⟩ := multiplier_bounds P hr hy
  rw [Real.norm_of_nonneg (mul_nonneg hl (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

theorem Fibre.cut_square (h : L.Fibre z) (hr : 0 < r) :
    L.cut r z ^ 2 = ∫ y, multiplier P r y * L.root .price (z,y)^2 ∂ray := by
  have _ := h.positive
  apply sq_sqrt
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
    mul_nonneg (multiplier_bounds P hr hy).1 (sq_nonneg _)

theorem Fibre.cut_bound (h : L.Fibre z) (hr : 0 < r) :
    L.cut r z ^ 2 ≤ (1+bonus P.ν)/r := by
  rw [h.cut_square hr]
  refine (integral_mono_ae (h.cut_integrable hr)
    (h.biased.1.const_mul ((1+bonus P.ν)/r)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
      mul_le_mul_of_nonneg_right (multiplier_bounds P hr hy).2 (sq_nonneg _)
  rw [integral_const_mul,h.biased.2,mul_one]
end Limit

end Sequence

end
end LSV.Calibration.CIR
