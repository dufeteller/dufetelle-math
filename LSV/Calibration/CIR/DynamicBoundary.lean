/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBiased

/-!
# An explicit common boundary budget for the localized estimates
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
open SmoothCut (θ C window)
variable (n : ℕ)


def ω (z : ℝ × ℝ) := √(max (U.nearZero n z) (U.biasedNear n z))
def decay (P : Parameters) := min (1/2) (P.ν/2)
def boundaryCost (P : Parameters) (T : ℝ) (m : ℕ) :=
  mass T m + T*ballConstant P T m*4^P.ν

theorem decay_pos (P : Parameters) : 0 < decay P :=
  lt_min (by norm_num) (half_pos P.positive)

theorem ω_meas : Measurable (U.ω n) :=
  ((U.nearZero_meas n).sup (U.biasedNear_meas n)).sqrt

theorem ω_bounds (hz : U.Values z) :
    U.ω n z ∈ Icc 0 1 ∧ U.nearZero n z ≤ U.ω n z ^ 2 ∧ U.biasedNear n z ≤ U.ω n z ^ 2 := by
  have hh := U.nearZero_bounds n hz
  have hi := U.biasedNear_bounds n hz.fibre
  unfold ω
  rw [sq_sqrt (le_max_of_le_left hh.1)]
  exact ⟨⟨sqrt_nonneg _,sqrt_le_one.mpr (max_le hh.2 hi.2)⟩,le_max_left ..,le_max_right ..⟩

theorem ω_upper (hz : U.Values z) :
    U.ω n z^2 ≤ √(radius n) + U.smallMass (4*√(radius n)) z := by
  by_cases hn : n = 0
  · have hh := U.ω_bounds n hz
    have hu := (U.smallMass_bounds (4*√(radius n)) hz.fibre).1
    have he : √(radius n) = 1 := by simp [hn,radius]
    nlinarith [hh.1.1,hh.1.2]
  rw [ω,sq_sqrt (le_max_of_le_left (U.nearZero_bounds n hz).1)]
  exact max_le ((U.nearZero_upper n hn hz.fibre).trans
    (le_add_of_nonneg_left (sqrt_nonneg _))) (U.biasedNear_upper n hn hz.fibre)

theorem boundary_budget (hm : P.ν ≤ m) :
    Budget U.law (fun z => U.ω n z^2) (boundaryCost P D.T m * radius n^decay P) := by
  have hr := radius_pos n
  have ht := D.pos
  have hk := ball_pos P ht m
  have hm' : 0 < mass D.T m := by unfold mass; positivity
  have h := (U.one_budget.scale (sqrt_nonneg (radius n))).add
    (U.window_budget hm (by positivity : 0 < 4*√(radius n)))
  obtain ⟨hi,hb⟩ := h.dominate ((U.ω_meas n).pow_const 2).aestronglyMeasurable (by
    filter_upwards [U.paid_values] with z hz
    rw [abs_of_nonneg (sq_nonneg _),mul_one]
    exact U.ω_upper n hz)
  refine ⟨hi,(le_abs_self _).trans (hb.trans ?_)⟩
  have hu := rpow_le_rpow_of_exponent_ge hr (radius_le n)
    (show decay P ≤ 1/2 from min_le_left ..)
  have hv := rpow_le_rpow_of_exponent_ge hr (radius_le n)
    (show decay P ≤ P.ν/2 from min_le_right ..)
  rw [boundaryCost,add_mul,mul_comm _ (mass D.T m),mul_rpow (by norm_num) (sqrt_nonneg _),
    ← mul_assoc (D.T*ballConstant P D.T m),Real.sqrt_eq_rpow,← rpow_mul hr.le,
    show (1/2:ℝ)*P.ν = P.ν/2 by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hu hm'.le)
    (mul_le_mul_of_nonneg_left hv (by positivity))

end Quadratic.Construction
end
end LSV.Calibration.CIR
