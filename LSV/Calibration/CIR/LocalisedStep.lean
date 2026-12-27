/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedPair
import LSV.Calibration.CIR.GainCost

/-!
# The small scale factor and both adjacent mass bounds in (69)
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


def movementSize (z : ℝ × ℝ) := √(radius (n+1)*(1+U.I z))
def movementCut (z : ℝ × ℝ) := min 1 (U.movementSize n z)

def stepFee (P : Parameters) := 2*√(gainConstant P)*√2
def relativeFee (P : Parameters) :=
  (1 + stepLimit P) + 2*Truncated.cost P.ν*stepFee P

theorem stepFee_pos (P : Parameters) : 0 < stepFee P := by
  have := gainConstant_pos P
  unfold stepFee
  positivity

theorem movement_sq : U.movementSize n z ^ 2 = radius (n+1)*(1+U.I z) := by
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have := radius_pos (n+1)
  exact sq_sqrt (by positivity)

theorem movement_le : U.movementCut n z ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (sqrt_nonneg _), min_le_left _ _⟩

theorem absolute_step (hz : U.Values z) :
    |U.layer (n+1) z - U.layer n z| ≤ stepFee P*U.movementSize n z*√(U.nearZero n z) := by
  obtain ⟨Q,_,hI,hL,hU⟩ := hz.profile
  have hh := (SmoothCut.estimate_four Q n).1
  rw [hL,hL,hI,hU] at hh
  have h : 0 ≤ U.I z := U.energy.row_positive _ _
  have hr := radius_pos n
  refine hh.trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ radius n*(1+U.I z))]
  unfold movementSize stepFee gainConstant
  rw [mul_assoc (2*√_) (√2),← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), SmoothCut.next]
  ring_nf

theorem estimate_sixty_nine (hz : U.Values z) :
    |U.layer (n+1) z-U.layer n z| / U.layer (n+1) z ≤ relativeFee P * U.movementCut n z := by
  obtain ⟨Q,_,hI,hL,_⟩ := hz.profile
  have h := (U.layer_bounds (n+1) hz).1.1
  have hh := (U.layer_bounds n hz).1.1
  have ht := stepLimit_pos P
  have hc := Truncated.cost_pos P.positive
  have hs := stepFee_pos P
  unfold relativeFee movementCut
  rcases le_total 1 (U.movementSize n z) with he|he
  · rw [min_eq_left he,mul_one]
    have ha := (SmoothCut.L_comparable Q n).2
    rw [hL,hL] at ha
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ h,add_mul,one_mul]
    exact (abs_sub _ _).trans (by rw [abs_of_pos h,abs_of_pos hh]; exact add_le_add_right ha _)
  rw [min_eq_right he,div_eq_mul_inv]
  have hv := (sq_le_sq₀ (sqrt_nonneg (U.nearZero n z)) zero_le_one).mp
    (by rw [sq_sqrt (U.nearZero_bounds n hz).1,one_pow]; exact (U.nearZero_bounds n hz).2)
  have hu := (U.absolute_step n hz).trans (mul_le_of_le_one_right
    (mul_nonneg hs.le (sqrt_nonneg _)) hv)
  have hi : radius (n+1)*U.I z ≤ 1 := by
    have := pow_le_pow_left₀ (show 0 ≤ U.movementSize n z from sqrt_nonneg _) he 2
    rw [U.movement_sq,one_pow] at this
    linarith [radius_pos (n+1)]
  have hw := Truncated.inverse Q (n+1)
  rw [hL,hI] at hw
  have ha := hw.trans (mul_le_mul_of_nonneg_left (show 1+radius (n+1)*U.I z ≤ 2 by linarith) hc.le)
  have hx : 0 ≤ U.movementSize n z := sqrt_nonneg _
  exact (mul_le_mul hu ha (inv_pos.mpr h).le (by positivity)).trans
    ((le_of_eq (by ring : stepFee P * U.movementSize n z * (Truncated.cost P.ν*2) =
      2*Truncated.cost P.ν*stepFee P*U.movementSize n z)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx))
end Quadratic.Construction
end
end LSV.Calibration.CIR
