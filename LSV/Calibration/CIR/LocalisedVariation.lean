/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedCancellation

/-!
# Variation bound separating the neighbouring flux difference from the smaller error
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

variable (f : ℕ → Field)


def variationFee (R : Orders P.ν b) := 2*relativeFee P+4*(1+√R.mark)

theorem variationFee_pos : 0 < variationFee R := by
  have := relativeFee_pos P
  unfold variationFee
  positivity

theorem variation_bound (hz : U.Values z) (hf : U.directionBound n i f H z) :
    |U.transported R n i f z| ≤ stepLimit P * |f (n+i+1) z-f (n+i) z| +
      variationFee R * U.movementCut (n+i) z * (directionFee P i*H) := by
  have hh := (abs_nonneg _).trans (U.direction_end n i f hz hf)
  have he := (directionFee_bounds P i).1
  have hp := one_pos.trans_le he
  have hm := (U.movement_le (n+i) (z := z)).1
  have hu := relativeFee_pos P
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · have hs : 1 ≤ stepLimit P := by unfold stepLimit; linarith [SmoothCut.one_le P.ν]
    refine (U.variation_initial R n f hz hf).trans (add_le_add
      (le_mul_of_one_le_left (abs_nonneg _) hs) (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm
  rw [U.transported_later R n i f hi]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le ..) (U.variation_window R n i f hz hf)).trans
  rw [abs_mul,mul_comm (|f (n+i+1) z-f (n+i) z|)]
  have he := U.difference_pair (n+i) hz (U.direction_kept R n i f hz hf (Nat.le_succ i))
  refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (U.kept_le R n i hz)
    (abs_nonneg _)) he) _).trans ?_
  unfold variationFee
  linarith only [show 0 ≤ relativeFee P * U.movementCut (n+i) z * (directionFee P i*H)
    by positivity]
end Quadratic.Construction
end
end LSV.Calibration.CIR
