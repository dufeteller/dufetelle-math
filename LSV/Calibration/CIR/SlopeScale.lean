/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CutMotion

/-!
# A uniform bound and pointwise decay for both horizontal multipliers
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


def speed : Mode → ℝ → ℝ
  | .plain => fun r => r
  | .weighted => fun r => r^2

theorem speed_pos (m : Mode) (hr : 0 < r) : 0 < speed m r := by
  cases m <;> simp only [speed] <;> positivity

theorem speed_limit (m : Mode) : Tendsto (speed m) (𝓝[>] 0) (𝓝 0) := by
  cases m
  · simpa only [speed,zero_pow (by decide : 2 ≠ 0)] using
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2
  exact nhdsWithin_le_nhds

theorem speed_bound (m : Mode) (hr : 0 < r) (hs : r ≤ 1) :
    speed m r ≤ 2*r*m.w r := by
  cases m
  · rw [speed,Mode.w,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]
  simp only [speed,Mode.w]; linarith

theorem multiplier_scale (m : Mode) (P : Parameters) (hr : 0 < r) (hs : r ≤ 1)
    {y : ℝ} (hy : 0 < y) :
    speed m r * multiplier P r y ≤ 2*(1+bonus P.ν) * m.w y := by
  have hw := (m.bounds hy).1
  have hb := bonus_pos P.positive
  rcases le_or_gt y r with he|he
  · simp only [multiplier,chi,he,ite_true,zero_div,mul_zero]
    positivity
  obtain ⟨hl,hu⟩ := multiplier_bounds P hr hy
  have ht := (speed_bound m hr hs).trans (mul_le_mul_of_nonneg_left
    (m.monotone hr he.le) (by positivity))
  exact (mul_le_mul ht hu hl (by positivity)).trans_eq (by field_simp)

theorem multiplier_decay (m : Mode) (P : Parameters) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => speed m r * multiplier P r y) (𝓝[>] 0) (𝓝 0) := by
  have ht := (speed_limit m).mul_const (1/y)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hy))] with r hr
  have hh : r < y/2 := hr
  simp [multiplier,chi,not_le.mpr (by linarith : r < y),not_le.mpr (by linarith : 2*r < y)]
end Limit

end Sequence

end
end LSV.Calibration.CIR
