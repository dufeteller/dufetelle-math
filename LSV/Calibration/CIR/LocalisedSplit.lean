/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedStep

/-!
# Splitting off the change of window in (70) and the initial increment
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


theorem initial_window (hz : U.Values z) :
    (U.windowTest R n (n+1)).value z = 1 ∧ (U.windowTest R n (n+1)).dx z = 0 := by
  apply U.test_low R n _ hz
  obtain ⟨Q,_,_,hL,_⟩ := hz.profile
  rw [← hL,← hL]
  by_contra! h
  have hh : R.Cross n (n+1) (SmoothCut.L Q) := by
    refine ⟨by omega,h,fun i hi hi' => ?_⟩
    rw [show i = n by omega]
    exact mul_le_mul_of_nonneg_right ((rpow_le_one (radius_pos n).le (radius_le n)
      R.α_pos.le).trans (by linarith [R.height_one])) (Truncated.positive Q _).le
  have := R.height_test hh
  have := R.gap_pos
  omega

theorem increment_start (hz : U.Values z) :
    U.increment R n 0 z = U.layer (n+1) z * (U.logStep n).value z := by
  simp only [increment,moving,kept,Truncated.Test.mul,Nat.add_zero,
    (U.initial_window R n hz).1,mul_one,sub_zero]

theorem estimate_seventy (hi : 0 < i) :
    U.increment R n i z = (U.layer (n+i+1) z-U.layer (n+i) z)*(U.kept R n i).value z -
      U.layer (n+i+1) z*(U.discarded R n i).value z := by
  have he : U.moving R n i z = U.layer (n+i) z*(U.kept R n i).value z := by
    cases i with
    | zero => omega
    | succ i => rfl
  rw [increment,he,discarded,Truncated.Test.sub,moving]
  ring

theorem initial_motion (hz : U.Values z) :
    |U.increment R n 0 z| ≤ stepLimit P * |U.layer (n+1) z-U.layer n z| := by
  obtain ⟨Q,_,_,hL,_⟩ := hz.profile
  have h := (SmoothCut.L_comparable Q n).1
  rw [hL,hL] at h
  have ha := (U.layer_bounds (n+1) hz).1.1
  have hb := (U.layer_bounds n hz).1.1
  rw [U.increment_start R n hz,U.logStep_value n hz,U.logCorrection_eq n hz,
    log_div ha.ne' hb.ne',abs_mul,abs_of_pos ha,abs_sub_comm,abs_sub_comm (U.layer (n+1) z)]
  exact Bin.movement hb ha (by unfold stepLimit; linarith [SmoothCut.one_le P.ν]) h

def alarm (z : ℝ × ℝ) :=
  (U.crossingSet R n (n+i+1)).indicator (fun _ => (1:ℝ)) z

theorem alarm_range : U.alarm R n i z ∈ Icc 0 1 := by
  by_cases h : z ∈ U.crossingSet R n (n+i+1) <;> simp [alarm,h]

theorem localised_split (hz : U.Values z) :
    |U.increment R n i z| ≤ stepLimit P * |U.layer (n+i+1) z-U.layer (n+i) z| +
      2*movingCap P*U.alarm R n i z := by
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · have hh := (U.alarm_range R n 0 (z := z)).1
    have hc : 0 < movingCap P := mul_pos (SmoothCut.pos _) (stepLimit_pos _)
    exact (U.initial_motion R n hz).trans (le_add_of_nonneg_right (by positivity))
  rw [U.estimate_seventy R n i hi]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (U.kept_le R n i hz) (abs_nonneg _)
  by_cases h : z ∈ U.crossingSet R n (n+i+1)
  · have hl := (U.layer_bounds (n+i+1) hz).1
    rw [alarm,indicator_of_mem h,mul_one,abs_mul,abs_of_pos hl.1]
    exact (mul_le_mul hl.2 (U.discarded_le R n i hz) (abs_nonneg _) (SmoothCut.pos _).le).trans_eq
      (by unfold movingCap; ring)
  rw [alarm,indicator_of_notMem h,(U.discarded_support R n i hz h).1,mul_zero,mul_zero,abs_zero]
end Quadratic.Construction
end
end LSV.Calibration.CIR
