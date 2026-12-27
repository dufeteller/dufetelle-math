/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedLoss

/-!
# The integrated source estimate (74) with a quadratic logarithmic loss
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
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)

open Truncated (sourcePower compareCost compare_pos shearPrice)


def sourceFee (R : Orders P.ν b) (u : ℝ) (j : ℕ) :=
  4*directionFee P j*compareCost P.ν*reactionPrice R +
    2*jacobianFee P j*compareCost P.ν*strainPrice R u

theorem sourceFee_pos (u : ℝ) (j : ℕ) : 0 < sourceFee R u j := by
  have := one_pos.trans_le (directionFee_bounds P j).1
  have := jacobianFee_pos P j
  have := compare_pos P.ν
  have := reactionPrice_pos R
  have := strainPrice_pos R u
  unfold sourceFee
  positivity

theorem massSource_bound : ∀ᵐ z ∂U.law,
    |U.massSource R n i z| ≤ sourceFee R D.H.hi (n+i+1) *
      radius (n+i+1)^sourcePower R.α * U.total z := by
  filter_upwards [U.paid_values,U.slope_limits,U.reaction_loss R n i,U.strain_loss R n i]
    with z hz hs hr ht
  have hu := one_pos.trans_le (U.total_bounds hz).1
  have hd := radius_pos (n+i+1)
  by_cases hh : U.insideWindow R n i z
  · have := reactionPrice_pos R
    have := strainPrice_pos R D.H.hi
    have he := U.estimate_seventy_five R n i (fun j => U.reaction j z) hz
      (by positivity : 0 ≤ reactionPrice R*radius (n+i+1)^sourcePower R.α*U.total z) (hr hh)
    have hf := U.estimate_seventy_five_dx R n i (fun j => U.flow j z) hz
      (by positivity : 0 ≤ strainPrice R D.H.hi*radius (n+i+1)^sourcePower R.α*U.total z)
      (hs _) (ht hh)
    rw [U.diffIncrement_value R n i U.reaction hz] at he
    exact (abs_sub _ _).trans ((add_le_add he hf).trans_eq (by unfold sourceFee; ring))
  have := sourceFee_pos R D.H.hi (n+i+1)
  rw [U.massSource_off R n i hz hh,abs_zero]
  positivity

theorem estimate_seventy_four (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Budget U.law (fun z => |U.massSource R n i z|)
      (sourceFee R D.H.hi (n+i+1)*scalePrice P D.T m b B H *
        radius (n+i+1)^sourcePower R.α * U.N) := by
  have hc := U.total_budget (by linarith [R.high] : 1 < b) (expense58_pos P b B H)
    (U.estimate_fifty_eight 0 R h ht)
  have := sourceFee_pos R D.H.hi (n+i+1)
  have := radius_pos (n+i+1)
  have hp := hc.scale (by positivity : 0 ≤ sourceFee R D.H.hi (n+i+1) *
    radius (n+i+1)^sourcePower R.α)
  obtain ⟨hi,hb⟩ := hp.dominate (g := fun z => |U.massSource R n i z|)
    (U.massSource_meas R n i).norm.aestronglyMeasurable
    (by simpa only [abs_abs] using U.massSource_bound R n i)
  refine ⟨hi,(le_abs_self _).trans (hb.trans_eq ?_)⟩
  unfold scalePrice
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
