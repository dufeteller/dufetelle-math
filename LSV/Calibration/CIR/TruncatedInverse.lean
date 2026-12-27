/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CriticalLoss

/-!
# Truncated reciprocal moments from conditional small-ball control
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

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}

variable {C : ℝ} {n : ℕ}


def reciprocal (L : F.Limit) (z : ℝ × ℝ) (n : ℕ) :=
  (Ici (radius n)).indicator (fun y => L.conditional (z,y)/y)

theorem Fibre.reciprocal_bounds (h : L.Fibre z) (n : ℕ) (y : ℝ) :
    L.reciprocal z n y ∈ Icc 0 (L.conditional (z,y)/radius n) := by
  have hn := h.nonnegative y
  have hr := radius_pos n
  by_cases hy : y ∈ Ici (radius n)
  · rw [reciprocal,indicator_of_mem hy]
    exact ⟨div_nonneg hn (hr.le.trans hy),div_le_div_of_nonneg_left hn hr hy⟩
  rw [reciprocal,indicator_of_notMem hy]
  exact ⟨le_rfl,by positivity⟩

theorem Fibre.reciprocal_integrable (h : L.Fibre z) (n : ℕ) :
    Integrable (L.reciprocal z n) ray := by
  refine (h.density.div_const (radius n)).mono'
    (((h.density.aemeasurable.div measurable_id.aemeasurable).aestronglyMeasurable).indicator
      measurableSet_Ici) ?_
  exact ae_of_all _ fun y => (Real.norm_of_nonneg (h.reciprocal_bounds n y).1).trans_le
      (h.reciprocal_bounds n y).2

theorem Critical.reciprocal_total (h : L.Critical C z) (n : ℕ) :
    (∫ y, L.reciprocal z n y ∂ray) ≤ 8*C/step n := by
  have hf := h.toFibre
  induction n with
  | zero =>
    refine (integral_mono (hf.reciprocal_integrable 0) (h.density.div_const (radius 0))
      (fun y => (hf.reciprocal_bounds 0 y).2)).trans ?_
    rw [integral_div,h.mass]
    norm_num [radius,step]
    linarith [h.large]
  | succ n ih =>
    let f := (Iio (radius n)).indicator (fun y => L.conditional (z,y))
    have hi : Integrable f ray := h.density.indicator measurableSet_Iio
    have hr := radius_pos (n+1)
    have h₁ (y : ℝ) : L.reciprocal z (n+1) y ≤ L.reciprocal z n y + f y/radius (n+1) := by
      by_cases hy : y ∈ Iio (radius n)
      · rw [show f y = _ from indicator_of_mem hy (fun v => L.conditional (z,v))]
        exact (hf.reciprocal_bounds _ _).2.trans
          (le_add_of_nonneg_left (hf.reciprocal_bounds _ _).1)
      have hh : radius n ≤ y := le_of_not_gt hy
      have hh' : radius (n+1) ≤ y := by rw [radius_succ]; linarith [radius_pos n]
      rw [show f y = 0 from indicator_of_notMem hy _,reciprocal,indicator_of_mem (mem_Ici.mpr hh'),
        reciprocal,indicator_of_mem (mem_Ici.mpr hh),zero_div,add_zero]
    refine (integral_mono (hf.reciprocal_integrable _) ((hf.reciprocal_integrable n).add
      (hi.div_const (radius (n+1)))) h₁).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hf.reciprocal_integrable n) (hi.div_const _),integral_div]
    refine (add_le_add ih (div_le_div_of_nonneg_right (h.bound n) hr.le)).trans_eq ?_
    rw [radius_succ,step_succ,radius]
    have := step_pos n
    field_simp
    ring
end Limit

end Sequence

end
end LSV.Calibration.CIR
