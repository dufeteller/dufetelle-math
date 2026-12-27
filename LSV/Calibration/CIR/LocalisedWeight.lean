/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedSplit

/-!
# Uniform square cost of the boundary and crossing weight in (71)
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


def edgeWeight (z : ℝ × ℝ) :=
  √(U.nearZero (n+i) z) + U.alarm R n i z

theorem edgeWeight_meas : Measurable (U.edgeWeight R n i) :=
  (U.nearZero_meas _).sqrt.add (measurable_const.indicator (U.crossing_meas R _ _))

theorem edgeWeight_bounds (hz : U.Values z) :
    U.edgeWeight R n i z ∈ Icc 0 2 := by
  have ha := U.alarm_range R n i (z := z)
  have he := sqrt_le_sqrt (U.nearZero_bounds (n+i) hz).2
  rw [sqrt_one] at he
  exact ⟨add_nonneg (sqrt_nonneg _) ha.1,(add_le_add he ha.2).trans_eq (by norm_num)⟩

def boundaryPrice (P : Parameters) (T : ℝ) (m : ℕ) :=
  mass T m + T*ballConstant P T m*3^P.ν

def edgePrice (R : Orders P.ν b) (T : ℝ) (m : ℕ) :=
  2*(boundaryPrice P T m * 2^P.ν + 2*(T*ballConstant P T m*R.windowSize^P.ν))

theorem near_budget (hm : P.ν ≤ m) :
    Budget U.law (U.nearZero n) (boundaryPrice P D.T m * 2^P.ν * radius (n+1)^P.ν) := by
  have hr := rpow_pos_of_pos (radius_pos n) P.ν
  have he := (U.boundary_gain n hm).scale hr.le
  have hv : (fun z => radius n^P.ν*(U.nearZero n z/radius n^P.ν)) = U.nearZero n := by
    funext z
    exact mul_div_cancel₀ _ hr.ne'
  rw [hv] at he
  rw [mul_assoc,← mul_rpow (by norm_num) (radius_pos _).le,SmoothCut.next,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  exact he

theorem alarm_budget (hm : P.ν ≤ m) :
    Budget U.law (U.alarm R n i) (2*(D.T*ballConstant P D.T m*R.windowSize^P.ν)*
      radius (n+i+1)^P.ν) := by
  have ha := U.crossing_meas R n (n+i+1)
  refine ⟨U.one_budget.integrable.indicator ha,?_⟩
  change (∫ z, (U.crossingSet R n (n+i+1)).indicator (fun _ => (1:ℝ)) z ∂U.law) ≤ _
  rw [integral_indicator ha,setIntegral_one_eq_measureReal]
  exact (U.estimate_sixty_two R n (n+i+1) hm).2

theorem edgeWeight_budget (hm : P.ν ≤ m) :
    Budget U.law (fun z => U.edgeWeight R n i z^2) (edgePrice R D.T m*radius (n+i+1)^P.ν) := by
  have hh := ((U.near_budget (n+i) hm).add (U.alarm_budget R n i hm)).scale two_pos.le
  obtain ⟨ha,hb⟩ := hh.dominate ((U.edgeWeight_meas R n i).pow_const 2).aestronglyMeasurable (by
    filter_upwards [U.paid_values] with z hz
    rw [abs_of_nonneg (sq_nonneg _),edgeWeight]
    have hm := U.alarm_range R n i (z := z)
    nlinarith only [sq_sqrt (U.nearZero_bounds (n+i) hz).1,
      sq_nonneg (√(U.nearZero (n+i) z)-U.alarm R n i z),
      mul_nonneg hm.1 (sub_nonneg.mpr hm.2)])
  exact ⟨ha,(le_abs_self _).trans (hb.trans_eq (by unfold edgePrice; ring))⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
