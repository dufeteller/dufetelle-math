/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicCancellation

/-!
# The source scale and the square root of the active ratio
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}


def reactionCost (P : Parameters) := 2*sourceCost P * √(3*C P.ν)

theorem reactionCost_pos (P : Parameters) : 0 < reactionCost P := by
  have hs := source_pos P
  have hc := SmoothCut.pos P.ν
  unfold reactionCost
  positivity

theorem reaction_total : ∀ᵐ z ∂U.law,
    |U.reaction n z| ≤ 2*sourceCost P * √(1/radius n)*U.total z := by
  filter_upwards [U.paid_values,U.F.paid_ac.ae_le (U.F.prices_ac.ae_le
    (U.reaction_six n))] with z hz ht
  have hr := radius_pos n
  have hc := source_pos P
  have hh := U.total_bounds hz
  have h₀ : 1 ≤ √(1/radius n) := one_le_sqrt.mpr ((one_le_div hr).mpr (radius_le n))
  have h₁ := one_le_mul_of_one_le_of_one_le h₀ hh.1
  have h₂ : √(U.I z) ≤ U.total z :=
    (sqrt_le_iff).mpr ⟨zero_le_one.trans hh.1,hh.2.1.trans (le_self_pow₀ hh.1 (by norm_num))⟩
  have h₃ : √(U.I z/radius n) ≤ √(1/radius n)*U.total z := by
    rw [show U.I z/radius n = 1/radius n * U.I z by ring,sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)
  exact ht.2.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hc.le).trans_eq (by ring))

theorem reactions : ∀ᵐ z ∂U.law,
    |U.reaction n z| ≤ reactionCost P * √(U.ratio n z/radius n)*U.total z ∧
    U.ratio n z*|U.reaction 0 z| ≤ reactionCost P * √(U.ratio n z/radius n)*U.total z := by
  filter_upwards [U.reaction_total n,U.reaction_total 0,U.paid_values] with z h h' hz
  have hc := SmoothCut.one_le P.ν
  have hk := SmoothCut.pos P.ν
  have hs := source_pos P
  have hr := radius_pos n
  have ht := zero_lt_one.trans_le (U.total_bounds hz).1
  have hb := U.ratio_pos n hz
  obtain ⟨hl,hu⟩ := U.ratio_bounds n hz
  have h₀ : √(1/radius n) ≤ √(3*C P.ν)*√(U.ratio n z/radius n) := by
    rw [← sqrt_mul (by positivity),← mul_div_assoc]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right hc hb.le]) hr.le)
  have h₁ : U.ratio n z ≤ √(3*C P.ν)*√(U.ratio n z/radius n) := by
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hu hb.le).trans_eq (by ring)
  rw [show radius 0 = 1 by simp [radius],div_one,sqrt_one,mul_one] at h'
  rw [reactionCost,mul_assoc (2*sourceCost P)]
  refine ⟨h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀
    (by positivity)) ht.le),?_⟩
  exact (mul_le_mul h₁ h' (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem band_scale (hj : j = n ∨ j = n+1) (he : U.band j i z) :
    √(U.ratio j z/radius j) ≤ 2*√((radius i)⁻¹/radius n) := by
  have hn := radius_pos n
  have hi := radius_pos i
  have hl : radius n/2 ≤ radius j := by
    rcases hj with rfl|rfl
    · linarith
    rw [SmoothCut.next]
  apply (sqrt_le_iff).mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  exact ⟨by positivity, ((div_le_div_of_nonneg_right he.2 (radius_pos j).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl)).trans_eq (by ring)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
