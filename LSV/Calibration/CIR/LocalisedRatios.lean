/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedValue

/-!
# Two simultaneous bounds for the ratios of masses on the support in (72)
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


def insideWindow (z : ℝ × ℝ) : Prop :=
  ∀ j, n ≤ j → j ≤ n+i → radius j^R.α*U.layer j z ≤ 2*R.height*U.layer n z

theorem increment_support (hz : U.Values z) (hh : ¬ U.insideWindow R n i z) :
    U.increment R n i z = 0 := by
  unfold insideWindow at hh
  push Not at hh
  obtain ⟨j,h₁,h₂,h₃⟩ := hh
  have he := (U.inactive R n i hz h₁ h₂ h₃).1
  have he' := (U.inactive R n (i+1) hz h₁ (by omega) h₃).1
  have ha : U.moving R n i z = 0 := by
    cases i with
    | zero => rfl
    | succ i => exact mul_eq_zero_of_right _ he
  rw [increment,ha,sub_zero]
  exact mul_eq_zero_of_right _ he'

def ratioPrice (R : Orders P.ν b) :=
  stepLimit P * (2*R.height) * Truncated.compareCost P.ν

theorem compareCost_le : Truncated.compareCost P.ν ≤ ratioPrice R := by
  have hh : 1 ≤ stepLimit P := by unfold stepLimit; linarith [SmoothCut.one_le P.ν]
  exact le_mul_of_one_le_left (Truncated.compare_pos P.ν).le
    (one_le_mul_of_one_le_of_one_le hh (by linarith [R.height_one]))

theorem estimate_seventy_two (hz : U.Values z) (hh : U.insideWindow R n i z)
    (hj : n ≤ j) (hj' : j ≤ n+i+1) :
    U.layer (n+i+1) z / U.layer j z ≤ ratioPrice R *
      min (radius j / radius (n+i+1)) (radius (n+i+1)^(-R.α)) := by
  obtain ⟨Q,_,_,hL,_⟩ := hz.profile
  have h₁ := (Truncated.compare_layers Q hj').2
  have h₂ := (Truncated.compare_layers Q hj).1
  have h₃ := (SmoothCut.L_comparable Q (n+i)).1
  rw [hL,hL] at h₁ h₂ h₃
  have hr := radius_pos (n+i+1)
  have hc := Truncated.compare_pos P.ν
  have hp := hc.trans_le (compareCost_le R)
  have ht := stepLimit_pos P
  have hm := R.height_pos
  have hj₀ := (U.layer_bounds j hz).1.1
  rw [mul_min_of_nonneg _ _ hp.le,le_min_iff]
  constructor
  · rw [div_le_iff₀ hj₀,← mul_div_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (compareCost_le R)
        (radius_pos _).le) hr.le) hj₀.le)
  rw [rpow_neg hr.le,← div_eq_mul_inv,div_le_div_iff₀ hj₀ (rpow_pos_of_pos hr _),mul_comm]
  have ha : radius (n+i+1)^R.α*U.layer (n+i) z ≤ 2*R.height*U.layer n z :=
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le
      (Truncated.decreasing (Nat.le_succ (n+i))) R.α_pos.le)
      (U.layer_bounds _ hz).1.1.le).trans (hh _ (Nat.le_add_right n i) (le_refl _))
  have hb := mul_le_mul_of_nonneg_left h₃ (rpow_nonneg hr.le R.α)
  refine hb.trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left h₂
    (by positivity))) ht.le).trans_eq (by unfold ratioPrice; ring)
end Quadratic.Construction
end
end LSV.Calibration.CIR
