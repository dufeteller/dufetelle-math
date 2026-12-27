/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentQuotient

/-!
# Comparison (61) between arbitrary dyadic levels
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}


open SmoothCut (L U θ C)
variable {i j n l : ℕ}


def compareCost (ν : ℝ) := 9*C ν

theorem compare_one (ν : ℝ) : 1 ≤ compareCost ν := by
  unfold compareCost; linarith [SmoothCut.one_le ν]

theorem compare_pos (ν : ℝ) : 0 < compareCost ν := one_pos.trans_le (compare_one _)

theorem decreasing (hi : i ≤ j) : radius j ≤ radius i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hi

theorem multiply (i j : ℕ) : radius (i+j) = radius i*radius j := pow_add _ _ _

theorem cutoff_levels (hν : 0 < ν) (hi : i ≤ j) (hy : 0 < y) :
    θ ν i y ≤ compareCost ν * θ ν j y ∧
    θ ν j y ≤ (compareCost ν * radius i /radius j) * θ ν i y := by
  have hc := SmoothCut.pos ν
  have hr := radius_pos i
  have hs := radius_pos j
  have h := decreasing hi
  have ha := (SmoothCut.level_bounds hν i hy).2.2
  have hb := (SmoothCut.level_bounds hν j hy).2.2
  have hh : y/(radius i+y) ≤ y/(radius j+y) :=
    div_le_div_of_nonneg_left hy.le (by positivity) (by linarith)
  have he : y/(radius j+y) ≤ (radius i/radius j)*(y/(radius i+y)) := by
    field_simp
    nlinarith
  unfold compareCost
  refine ⟨ha.2.trans ?_,hb.2.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (hh.trans hb.1) hc.le]
  have hu := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left ha.1
    (by positivity : 0 ≤ radius i/radius j))) (show 0 ≤ 3*C ν by positivity)
  exact hu.trans_eq (by ring)

theorem compare_layers (Q : Profile ν) (hi : i ≤ j) :
    L Q i ≤ compareCost ν * L Q j ∧
    L Q j ≤ (compareCost ν * radius i/radius j) * L Q i :=
  ⟨SmoothCut.compare Q fun _ hy => (cutoff_levels Q.positive hi hy).1,
    SmoothCut.compare Q fun _ hy => (cutoff_levels Q.positive hi hy).2⟩

namespace Orders
variable (R : Orders ν b)

theorem exists_gap : ∃ l : ℕ, 0 < l ∧ 4*C ν*(radius l)^R.α < 1 := by
  have h := (radius_limit.rpow_const (Or.inr R.α_pos.le)).const_mul (4*C ν)
  rw [zero_rpow R.α_pos.ne',mul_zero] at h
  exact ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds one_pos))).exists

def gap := R.exists_gap.choose
def height := (compareCost ν+1)/radius R.gap

theorem gap_pos : 0 < R.gap := R.exists_gap.choose_spec.1
theorem gap_cost : 4*C ν*(radius R.gap)^R.α < 1 := R.exists_gap.choose_spec.2

theorem height_one : 1 ≤ R.height := by
  rw [height,le_div_iff₀ (radius_pos _)]
  linarith [radius_le R.gap,compare_one ν]

theorem height_pos : 0 < R.height := one_pos.trans_le R.height_one

end Orders

end Truncated
end
end LSV.Calibration.CIR
