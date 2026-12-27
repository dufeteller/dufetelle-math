/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionTurn

/-!
# Gain of a square root on the unit flux and on each active band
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

variable {c B H : ℝ}


def gateCost (P : Parameters) (u c : ℝ) :=
  coefficient P u * (c+√(c*C P.ν)+3*C P.ν)

theorem flow_dispersion (hc : 0 < c) (hd : U.Dispersion c) :
    ∀ᵐ z ∂U.law, |U.flow 0 z| ≤ gateCost P D.H.hi c * √(U.ℒ z) * U.scale z := by
  filter_upwards [U.paid_values,U.dispersion_control hd,U.turn_dispersion hc hd,
    U.F.paid_ac.ae_le U.F.price_dates] with z hz he ht hs
  have ha := U.flow_bound 0 (a := 0) hs
  rw [mul_zero,sub_zero,sub_zero,abs_of_nonneg (U.Z_bounds 0 hz.fibre).1] at ha
  have hu := U.scale_bounds z
  have hl := U.ℒ_bounds hz.fibre
  have hm := SmoothCut.pos P.ν
  have hh : U.ℒ z ≤ √(U.ℒ z) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hl.1.le,pow_two]
    exact mul_le_of_le_one_left hl.1.le hl.2
  have hb := mul_le_mul hu.2.1 (he.2.trans (mul_le_mul_of_nonneg_left hh hc.le))
    (U.Z_bounds 0 hz.fibre).1 (zero_le_one.trans hu.1)
  have hg := (U.gate_mixed hz.fibre).trans (le_mul_of_one_le_right (by positivity) hu.1)
  refine ha.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb ht) hg)
    (zero_le_one.trans (coefficient_one ..))).trans_eq ?_)
  unfold gateCost
  ring

theorem band_gain (hz : U.Values z) (he : U.region n i z) :
    U.ratio n z * √(U.ℒ z) ≤ √(stepCost P*C P.ν) * √((radius i)⁻¹) := by
  have hl := (U.ℒ_bounds hz.fibre).1
  have hr := (U.region_upper n i hz he).1
  have hs := zero_lt_one.trans_le (step_one P)
  have hc := SmoothCut.pos P.ν
  have hp := radius_pos i
  have hh := (U.layer_bounds n hz).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hl.le,sq_sqrt (by positivity),sq_sqrt (by positivity),
    pow_two,mul_assoc,← U.layer_ratio n hz]
  exact (mul_le_mul hr hh.2 hh.1.le (by positivity)).trans_eq (by ring)
end Quadratic.Construction
end
end LSV.Calibration.CIR
