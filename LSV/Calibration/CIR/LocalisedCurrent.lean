/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedVariation
import LSV.Calibration.CIR.DynamicFlowJump

/-!
# The normalised flux in (73) with a single logarithmic loss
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


def fluxLead (P : Parameters) (u : ℝ) := stepLimit P * (2*fee P u)
def fluxTail (R : Orders P.ν b) (u : ℝ) :=
  variationFee R * ratioPrice R * (1+fee P u)

def massFlux := U.transported R n i U.flow

theorem massFlux_meas : Measurable (U.massFlux R n i) :=
  U.transported_meas R n i U.flow U.flow_meas

theorem fluxLead_pos (P : Parameters) (u : ℝ) : 0 < fluxLead P u :=
  mul_pos (stepLimit_pos P) (mul_pos two_pos (fee_pos P u))

theorem fluxTail_pos (u : ℝ) : 0 < fluxTail R u := by
  have := variationFee_pos R
  have := (Truncated.compare_pos P.ν).trans_le (compareCost_le R)
  have := fee_pos P u
  unfold fluxTail
  positivity

theorem flow_direction (hz : U.Values z) (hh : U.insideWindow R n i z)
    (hf : ∀ j, |U.flow j z| ≤ (1+fee P D.H.hi)*U.scale z) :
    U.directionBound n i U.flow (ratioPrice R * radius (n+i+1)^(-R.α) *
      ((1+fee P D.H.hi)*U.scale z)) z := by
  have hp := (Truncated.compare_pos P.ν).trans_le (compareCost_le R)
  have hr := radius_pos (n+i+1)
  intro j hj hj'
  have he := (U.estimate_seventy_two R n i hz hh hj hj').trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le)
  exact mul_le_mul he (hf j) (abs_nonneg _) (by positivity)

theorem estimate_seventy_three : ∀ᵐ z ∂U.law,
    |U.massFlux R n i z| ≤
      fluxLead P D.H.hi * (U.scale z*U.ω (n+i) z) +
      (fluxTail R D.H.hi * directionFee P i * radius (n+i+1)^(-R.α)) *
        (U.scale z*U.movementCut (n+i) z) := by
  filter_upwards [U.paid_values,ae_all_iff.mpr U.flow_scale,U.flow_move (n+i)] with z hz hf ht
  by_cases hh : U.insideWindow R n i z
  · have hs := U.variation_bound R n i U.flow hz (U.flow_direction R n i hz hh hf)
    refine hs.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ht (stepLimit_pos P).le) _).trans_eq ?_)
    unfold fluxLead fluxTail
    ring
  have hw := (U.ω_bounds (n+i) hz).1.1
  have he := (U.movement_le (n+i) (z := z)).1
  have hr := radius_pos (n+i+1)
  have hv := one_pos.trans_le (directionFee_bounds P i).1
  have ha := fluxLead_pos P D.H.hi
  have hb := fluxTail_pos R D.H.hi
  have hs := one_pos.trans_le (U.scale_bounds z).1
  rw [massFlux,U.transported_support R n i U.flow hz hh,abs_zero]
  positivity
end Quadratic.Construction
end
end LSV.Calibration.CIR
