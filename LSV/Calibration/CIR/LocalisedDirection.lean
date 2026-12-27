/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedTransport

/-!
# Measuring a direction in units of the finest mass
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


def directionBound (H : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ j, n ≤ j → j ≤ n+i+1 → U.layer (n+i+1) z / U.layer j z * |f j z| ≤ H

def directionFee (P : Parameters) (i : ℕ) := 1 + stepLimit P + productFee P (i+1)

theorem directionFee_bounds (P : Parameters) (i : ℕ) :
    1 ≤ directionFee P i ∧ stepLimit P ≤ directionFee P i ∧
    ∀ j ≤ i+1, productFee P j ≤ directionFee P i := by
  have ht := stepLimit_pos P
  have hc := productFee_pos P (i+1)
  unfold directionFee
  refine ⟨by linarith,by linarith,fun j hj => ?_⟩
  have hk := one_pos.trans_le Bin.K_one
  apply le_add_of_nonneg_of_le (by positivity)
  unfold productFee
  gcongr

theorem relativeFee_pos (P : Parameters) : 0 < relativeFee P := by
  have := stepLimit_pos P
  have := Truncated.cost_pos P.positive
  have := stepFee_pos P
  unfold relativeFee
  positivity

theorem direction_end (hz : U.Values z) (hf : U.directionBound n i f H z) :
    |f (n+i+1) z| ≤ H := by
  have h := hf (n+i+1) (by omega) le_rfl
  rwa [div_self (U.layer_bounds (n+i+1) hz).1.1.ne',one_mul] at h

theorem direction_log (hz : U.Values z) (hf : U.directionBound n i f H z)
    (hj : n ≤ j) (hj' : j ≤ n+i+1) :
    |U.logDir f z j| ≤ H / U.layer (n+i+1) z := by
  rw [logDir,abs_div,abs_of_pos (U.layer_bounds j hz).1.1,le_div_iff₀ (U.layer_bounds _ hz).1.1]
  exact (le_of_eq (by ring : _ = U.layer (n+i+1) z / U.layer j z * |f j z|)).trans (hf j hj hj')

theorem direction_kept (hz : U.Values z) (hf : U.directionBound n i f H z) (hj : j ≤ i+1) :
    U.layer (n+i+1) z * |U.dKept R n j f z| ≤ directionFee P i*H := by
  have hl := (U.layer_bounds (n+i+1) hz).1.1
  have h := U.partial_bound R n j (U.logDir f z) hz
    (fun _ h h' => U.direction_log n i f hz hf h h') (by omega) (by omega)
  have hh := (abs_nonneg _).trans (U.direction_end n i f hz hf)
  refine (mul_le_mul_of_nonneg_left h hl.le).trans ?_
  rw [mul_left_comm,mul_div_cancel₀ _ hl.ne']
  exact mul_le_mul_of_nonneg_right ((directionFee_bounds P i).2.2 _ hj) hh

include R in
theorem logStep_relative (hz : U.Values z) :
    |(U.logStep n).value z| ≤ stepLimit P * (relativeFee P*U.movementCut n z) := by
  have hl := (U.layer_bounds (n+1) hz).1.1
  have h := U.initial_motion R n hz
  rw [U.increment_start R n hz,abs_mul,abs_of_pos hl] at h
  have hh := mul_le_mul_of_nonneg_left (U.estimate_sixty_nine n hz) (stepLimit_pos P).le
  rw [← mul_div_assoc,div_le_iff₀' hl] at hh
  exact le_of_mul_le_mul_left (h.trans hh) hl
end Quadratic.Construction
end
end LSV.Calibration.CIR
