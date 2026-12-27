/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedSource

/-!
# Cost of the reaction and of the flux contracted with the coefficient derivative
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


def reactionPrice (R : Orders P.ν b) := sourceCost P * (2*ratioPrice R)
def strainPrice (R : Orders P.ν b) (u : ℝ) :=
  coefficient P u * (3*C P.ν) * shearPrice (ratioPrice R) (slopeCharge P) (C P.ν)

theorem reactionPrice_pos : 0 < reactionPrice R :=
  mul_pos (source_pos _) (mul_pos two_pos ((compare_pos _).trans_le (compareCost_le R)))

theorem strainPrice_pos (u : ℝ) : 0 < strainPrice R u := by
  have := one_pos.trans_le (coefficient_one P u)
  have := SmoothCut.pos P.ν
  have := (compare_pos _).trans_le (compareCost_le R)
  have := slopeCharge_pos P
  unfold strainPrice shearPrice
  positivity

theorem service_price (hz : U.Values z) :
    U.J z^2*U.M z/U.layer n z ≤ 3*U.total z := by
  have hl := (U.layer_bounds n hz).1.1
  have he := (U.layer_bounds n hz).2.1
  have ht := (U.ℒ_bounds hz.fibre).1
  have hm : 0 < U.M z := Physical.mean_pos _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (U.total_bounds hz).2.2.2 (by norm_num : (0:ℝ) ≤ 3))
  rw [burden,← mul_div_assoc,div_le_div_iff₀ hl ht]
  nlinarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ U.J z^2 * U.M z by positivity),mul_pos hm hl]

theorem reaction_loss : ∀ᵐ z ∂U.law, U.insideWindow R n i z →
    ∀ l, n ≤ l → l ≤ n+i+1 →
    U.layer (n+i+1) z/U.layer l z*|U.reaction l z| ≤
      reactionPrice R*radius (n+i+1)^sourcePower R.α*U.total z := by
  have hv := U.F.paid_ac.ae_le (U.F.prices_ac.ae_le (ae_all_iff.mpr U.reaction_six))
  filter_upwards [U.paid_values,hv] with z hz hs hh l hl hl'
  have ht := div_pos (U.layer_bounds (n+i+1) hz).1.1 (U.layer_bounds l hz).1.1
  have ha := (compare_pos _).trans_le (compareCost_le R)
  have hc := U.total_bounds hz
  have he := Truncated.reaction_loss (radius_pos _) (radius_pos l) (radius_le _) ht.le ha.le
    (U.estimate_seventy_two R n i hz hh hl hl') (U.energy.row_positive _ _) hc.1 hc.2.1
  refine (mul_le_mul_of_nonneg_left (hs l).2 ht.le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (source_pos _).le).trans_eq (by unfold reactionPrice; ring)

theorem strain_loss : ∀ᵐ z ∂U.law, U.insideWindow R n i z →
    ∀ l, n ≤ l → l ≤ n+i+1 →
    U.layer (n+i+1) z/U.layer l z*|U.flow l z| * U.slopeLimit (n+i+1) z ≤
      strainPrice R D.H.hi*radius (n+i+1)^sourcePower R.α*U.total z := by
  filter_upwards [U.paid_values,ae_all_iff.mpr U.flow_six] with z hz hs hh l hl hl'
  have ht := (U.layer_bounds (n+i+1) hz).1
  have hu := (U.layer_bounds l hz).1.1
  have ha := (compare_pos _).trans_le (compareCost_le R)
  have hc := U.total_bounds hz
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have he := Truncated.flux_loss (radius_pos _) (radius_le _) (radius_pos l) (radius_le _)
    ha.le (slopeCharge_pos P).le ht.1 hu hm R.α_pos (U.estimate_seventy_two R n i hz hh hl hl')
    ht.2 hx hc.1 hc.2.2.1 (U.service_price l hz)
  have hf := hs l
  rw [U.biased_eq l hz.fibre] at hf
  have hp := one_pos.trans_le (coefficient_one P D.H.hi)
  have hv := SmoothCut.pos P.ν
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (div_pos ht.1 hu).le)
    (show 0 ≤ U.slopeLimit (n+i+1) z from sqrt_nonneg _)).trans ?_
  rw [mul_left_comm (U.layer _ _ / _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ coefficient P D.H.hi * (3*C P.ν))).trans_eq
    (by unfold strainPrice; ring)
end Quadratic.Construction
end
end LSV.Calibration.CIR
