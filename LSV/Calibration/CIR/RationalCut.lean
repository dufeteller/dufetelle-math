/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MeanCost

/-!
# A compensated rational cutoff for the unweighted flux estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Truncation
variable {ν r y : ℝ}


/-- The factor 1/(1+y/r) replaces the piecewise primitive of the sharp cutoff. -/
def tail (r y : ℝ) := r/(r+y)
def slope (r y : ℝ) := -r/(r+y)^2
def cut (ν r y : ℝ) := y/(r+y) + y*r/(ν*(r+y)^2)
def cap (ν : ℝ) := 1+1/ν

theorem cap_pos (hn : 0 < ν) : 0 < cap ν := by unfold cap; positivity

theorem derivative (hr : 0 < r) (hy : 0 < y) : HasDerivAt (tail r) (slope r y) y := by
  simpa only [slope,tail,mul_one,zero_mul,zero_sub] using!
    ((hasDerivAt_const y r).div ((hasDerivAt_id' y).const_add r) (by positivity))

theorem tail_bounds (hr : 0 < r) (hy : 0 < y) :
    0 ≤ tail r y ∧ tail r y ≤ 1 ∧ y*tail r y^2 ≤ r := by
  have hp := add_pos hr hy
  have hl : tail r y ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hh : 0 ≤ tail r y := div_nonneg hr.le hp.le
  refine ⟨hh,hl,(mul_le_mul_of_nonneg_left (by nlinarith : tail r y^2 ≤ tail r y) hy.le).trans ?_⟩
  rw [tail,← mul_div_assoc,div_le_iff₀ hp]
  nlinarith [sq_nonneg r]

theorem cut_bounds (hn : 0 < ν) (hr : 0 < r) (hy : 0 < y) :
    0 ≤ cut ν r y ∧ cut ν r y ≤ cap ν ∧ r*cut ν r y ≤ cap ν*y := by
  have hp := add_pos hr hy
  have hl : y/(r+y) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hh : cut ν r y = y/(r+y) * (1+tail r y/ν) := by
    unfold cut tail
    field_simp
  have hu : 1+tail r y/ν ≤ cap ν :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (tail_bounds hr hy).2.1 hn.le)
  refine ⟨by unfold cut; positivity,?_,?_⟩
  · rw [hh]
    exact (mul_le_of_le_one_left (by unfold tail; positivity) hl).trans hu
  rw [hh,← mul_assoc,mul_comm (cap ν)]
  have he : r*(y/(r+y)) ≤ y := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith [sq_nonneg y]
  exact mul_le_mul he hu (by unfold tail; positivity) hy.le

theorem cut_limit (hn : 0 < ν) (hy : 0 < y) :
    Tendsto (fun r => cut ν r y) (𝓝 0) (𝓝 1) := by
  have hc : ContinuousAt (fun r => cut ν r y) 0 := by
    unfold cut
    fun_prop (disch := positivity)
  simpa [cut,hy.ne'] using hc.tendsto

variable {m : Mode}

theorem tail_growth (hr : 0 < r) : m.Growth (tail r) :=
  Mode.Growth.bounded (by unfold tail; fun_prop) fun _ hy =>
    (abs_of_nonneg (tail_bounds hr hy).1).trans_le (tail_bounds hr hy).2.1

theorem slope_growth (hr : 0 < r) : m.Growth (slope r) := by
  apply Mode.Growth.bounded (K := r/r^2) (by unfold slope; fun_prop)
  intro x hx
  rw [slope,abs_div,abs_neg,abs_of_pos hr,abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_left hr.le (by positivity) (by gcongr; linarith)

theorem cut_growth (hn : 0 < ν) (hr : 0 < r) : m.Growth (cut ν r) :=
  Mode.Growth.bounded (by unfold cut; fun_prop) fun _ hy =>
    (abs_of_nonneg (cut_bounds hn hr hy).1).trans_le (cut_bounds hn hr hy).2.1

end Truncation

end
end LSV.Calibration.CIR
