/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedWeight

/-!
# Smallness of each normalised mass increment in (71)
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)


def changeCost (R : Orders P.ν b) :=
  stepLimit P * stepFee P + 2*movingCap P*(1+√R.mark)

theorem changeCost_pos : 0 < changeCost R := by
  have := stepLimit_pos P
  have := stepFee_pos P
  have := SmoothCut.pos P.ν
  unfold changeCost movingCap
  positivity

theorem movement_floor (hz : U.Values z) (hh : z ∈ U.crossingSet R n (n+i+1)) :
    1 ≤ (1+√R.mark) * U.movementCut (n+i) z := by
  have hm := R.mark_pos
  have hr := radius_pos (n+i+1)
  have he := (U.crossing_bounds R n (n+i+1) hz hh).2.1
  have hu : 0 ≤ U.movementSize (n+i) z := sqrt_nonneg _
  have hv : 1 ≤ √R.mark * U.movementSize (n+i) z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,sq_sqrt hm.le,U.movement_sq]
    exact he.trans (by nlinarith only [mul_pos hm hr])
  unfold movementCut
  rcases le_total 1 (U.movementSize (n+i) z) with h|h
  · rw [min_eq_left h,mul_one]
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  rw [min_eq_right h,add_mul,one_mul]
  exact hv.trans (le_add_of_nonneg_left hu)

theorem alarm_small (hz : U.Values z) :
    U.alarm R n i z ≤ (1+√R.mark)*U.movementSize (n+i) z*U.alarm R n i z := by
  by_cases hh : z ∈ U.crossingSet R n (n+i+1)
  · rw [alarm,indicator_of_mem hh,mul_one]
    exact (U.movement_floor R n i hz hh).trans (mul_le_mul_of_nonneg_left
      (min_le_right _ _) (by positivity))
  rw [alarm,indicator_of_notMem hh,mul_zero]

theorem increment_bound (hz : U.Values z) : |U.increment R n i z| ≤ 2*movingCap P :=
  (abs_sub _ _).trans ((add_le_add (U.moving_bound R n (i+1) hz)
    (U.moving_bound R n i hz)).trans_eq (two_mul _).symm)

theorem estimate_seventy_one (hz : U.Values z) :
    |U.increment R n i z| ≤ changeCost R * U.movementSize (n+i) z * U.edgeWeight R n i z := by
  have hs := stepLimit_pos P
  have hf := stepFee_pos P
  have hc : 0 < movingCap P := mul_pos (SmoothCut.pos _) hs
  have hm : 0 ≤ U.movementSize (n+i) z := sqrt_nonneg _
  have ha := (U.alarm_range R n i (z := z)).1
  refine (U.localised_split R n i hz).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (U.absolute_step (n+i) hz) hs.le)
    (mul_le_mul_of_nonneg_left (U.alarm_small R n i hz) (show 0 ≤ 2*movingCap P by positivity))).trans ?_)
  unfold changeCost edgeWeight
  rw [add_mul (stepLimit P * stepFee P),add_mul (stepLimit P * stepFee P * _)]
  apply add_le_add
  · exact (le_of_eq (by ring : stepLimit P*(stepFee P*U.movementSize (n+i) z*
      √(U.nearZero (n+i) z)) = stepLimit P * stepFee P * U.movementSize (n+i) z *
        √(U.nearZero (n+i) z))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) (by positivity))
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) (by positivity)
end Quadratic.Construction
end
end LSV.Calibration.CIR
