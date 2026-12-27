/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.VerticalLoss

/-!
# Mass compensation for profiles with weighted energy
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


variable {L}
theorem Fibre.retention (h : L.Fibre z) (r : ℝ) :
    Integrable (fun y => chi P.ν r y * L.conditional (z,y)) ray ∧
    1 - L.residual r z ∈ Icc 0 (1 + bonus P.ν) := by
  have hm : Measurable (chi P.ν r) :=
    (chi_measurable P.ν).comp (measurable_const.prodMk measurable_id)
  have hn (y : ℝ) := mul_nonneg (chi_bounds P.positive r y).1 (h.nonnegative y)
  have hu (y : ℝ) := mul_le_mul_of_nonneg_right (chi_bounds P.positive r y).2 (h.nonnegative y)
  have hi : Integrable (fun y => chi P.ν r y * L.conditional (z,y)) ray := by
    refine (h.density.const_mul (1+bonus P.ν)).mono'
      (hm.aestronglyMeasurable.mul h.density.aestronglyMeasurable) ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (hn y)).trans_le (hu y)
  rw [residual,sub_sub_cancel]
  refine ⟨hi,integral_nonneg hn,(integral_mono hi (h.density.const_mul _) hu).trans_eq ?_⟩
  rw [integral_const_mul,h.mass,mul_one]

theorem Fibre.cut_eq (h : L.Fibre z) (r : ℝ) :
    L.cut r z = √(1-L.residual r z)/√(mean L.p z) := by
  rw [cut,residual,sub_sub_cancel,← Real.sqrt_div' _ (mean_pos L.p z).le,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.horizontal,ae_restrict_mem measurableSet_Ioi] with y he hy
  have hp : 0 < y := hy
  rw [he,multiplier]
  have := mean_pos L.p z
  field_simp

theorem Fibre.loss_bounds (h : L.Fibre z) (r : ℝ) :
    L.lossDensity r z ∈ Icc 0 (F.q.q z * L.residual r z ^ 2) := by
  have hm := mean_pos L.p z
  have hq := h.positive
  have hs := Real.sq_sqrt (h.retention r).2.1
  unfold lossDensity defect
  refine ⟨by positivity,?_⟩
  rw [h.cut_eq,← one_div,← sub_div,div_pow,sq_sqrt hm.le,
    show ∀ a : ℝ, a/mean L.p z * (F.q.q z * mean L.p z) = F.q.q z * a from
      fun _ => by field_simp]
  apply mul_le_mul_of_nonneg_left _ hq.le
  set a := √(1-L.residual r z)
  have hn : 0 ≤ a := sqrt_nonneg _
  calc
    _ ≤ (1-a)^2 * (1+a)^2 := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    _ = _ := by rw [← mul_pow]; congr 1; nlinarith

theorem loss_integrable (L : F.Limit) (S : Strip D) (r : ℝ) :
    Integrable (L.lossDensity r) S.area := by
  obtain ⟨l,b,_,hb,hq⟩ := S.prices F
  refine (integrable_const (b*(1+bonus P.ν)^2)).mono'
    (L.lossDensity_measurable r).aestronglyMeasurable ?_
  filter_upwards [S.ae,ae_mono (S.le_base P) L.fibres] with z hz hf
  obtain ⟨hl,hu⟩ := hf.loss_bounds r
  rw [Real.norm_of_nonneg hl]
  refine hu.trans (mul_le_mul (hq _ hz).2 ?_ (sq_nonneg _) hb.le)
  obtain ⟨ha,hb'⟩ := (hf.retention r).2
  exact sq_le_sq' (by linarith) (by linarith [bonus_pos P.positive])
end Limit

end Sequence

end
end LSV.Calibration.CIR
