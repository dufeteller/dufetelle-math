/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedRatios
import LSV.Calibration.CIR.LocalisedHolder

/-!
# The time derivative estimate in (76) at any regularisation length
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


theorem moving_weight (a : ℕ) :
    Budget U.law (fun z => radius a*(1+U.I z))
      ((mass D.T m+1)*(radius a*U.N)) := by
  have hh := (U.one_budget.add U.energy_budget.2).scale (radius_pos a).le
  refine ⟨hh.integrable,hh.upper.trans ?_⟩
  have ht := D.pos
  have hc : 0 < mass D.T m := by unfold mass; positivity
  have hi := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hc.le U.one_le)
    (radius_pos a).le
  linarith only [hi]

theorem moving_size_meas : Measurable (U.movementSize n) :=
  (measurable_const.mul (measurable_const.add (U.energy.row_meas .factor))).sqrt

theorem increment_meas : Measurable (U.increment R n i) :=
  (U.moving_meas R n (i+1)).sub (U.moving_meas R n i)

def changeCharge (R : Orders P.ν b) (T : ℝ) (m : ℕ) (B : ℝ) :=
  2*changeCost R*(mass T m+(mass T m+1)+edgePrice R T m+B)

theorem estimate_seventy_six_time {W : ℝ} {w : Field} (hm : P.ν ≤ m) (hw : 0 < W)
    (hv : Budget U.law (fun z => (|w z|/W)^(R.k:ℝ)) B)
    (ha : AEStronglyMeasurable w U.law) :
    Integrable (fun z => w z*U.increment R n i z) U.law ∧
    |∫ z, w z*U.increment R n i z ∂U.law| ≤ changeCharge R D.T m B *
      W * radius (n+i+1)^Gain.eta P.ν R.k * √U.N := by
  have hr := radius_pos (n+i+1)
  have hn := one_pos.trans_le U.one_le
  have hc := changeCost_pos R
  have he := Truncated.triple_budget R.large (mul_pos hr hn)
    (rpow_pos_of_pos hr P.ν) hw U.one_budget (U.moving_weight (n+i+1))
    (U.edgeWeight_budget R n i hm) hv (by
      filter_upwards [U.paid_values] with z hz
      have hi : 0 ≤ U.I z := U.energy.row_positive _ _
      exact ⟨U.edgeWeight_bounds R n i hz,by positivity⟩)
    (ha.norm.mul (((U.moving_size_meas (n+i)).mul (U.edgeWeight_meas R n i)).aestronglyMeasurable))
  obtain ⟨hi,hb⟩ := (he.scale hc.le).dominate (ha.mul (U.increment_meas R n i).aestronglyMeasurable)
    (by
      filter_upwards [U.paid_values] with z hz
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_mul_of_nonneg_left (U.estimate_seventy_one R n i hz)
        (abs_nonneg _)).trans_eq (by unfold movementSize; ring))
  refine ⟨hi,hb.trans_eq ?_⟩
  rw [Real.sqrt_mul hr.le,← rpow_mul hr.le,Gain.eta,rpow_add hr,← sqrt_eq_rpow]
  unfold changeCharge
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
