/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingProduct

/-!
# Support of each discarded increment and uniform bound for the retained terms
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


def stepLimit (P : Parameters) := 18*SmoothCut.C P.ν

theorem stepLimit_pos (P : Parameters) : 0 < stepLimit P :=
  mul_pos (by norm_num) (SmoothCut.pos _)

theorem logStep_le (hz : U.Values z) :
    |(U.logStep n).value z| ≤ stepLimit P := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  rw [U.logStep_value n hz,U.logCorrection_eq n hz,← he,← he]
  have h := SmoothCut.L_comparable Q n
  have hn := Truncated.positive Q n
  have hi := Truncated.positive Q (n+1)
  have hu := log_le_sub_one_of_pos (div_pos hi hn)
  have hl := log_le_sub_one_of_pos (div_pos hn hi)
  rw [← inv_div,log_inv,inv_div] at hl
  have ha := (div_le_iff₀ hn).mpr h.1
  have hb := (div_le_iff₀ hi).mpr h.2
  unfold stepLimit
  rw [abs_le]
  constructor <;> linarith

theorem window_bound : |(U.windowTest R n i).value z| ≤ 1 := by
  have h := Truncated.clip_range ((U.windowArg R n i).value z)
  exact (abs_of_nonneg h.1).trans_le h.2

theorem kept_le (hz : U.Values z) :
    |(U.kept R n i).value z| ≤ stepLimit P := by
  induction i with
  | zero => exact U.logStep_le n hz
  | succ i ih =>
    rw [kept,Truncated.Test.mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (U.window_bound R n _)).trans ih

theorem discarded_le (hz : U.Values z) :
    |(U.discarded R n i).value z| ≤ 2*stepLimit P :=
  (abs_sub _ _).trans ((add_le_add (U.kept_le R n i hz)
    (U.kept_le R n (i+1) hz)).trans_eq (two_mul _).symm)

theorem inactive (hz : U.Values z) (hj : n ≤ j) (hi : j ≤ n+i)
    (hh : 2*R.height*U.layer n z < radius j^R.α*U.layer j z) :
    (U.kept R n i).value z = 0 ∧ (U.kept R n i).dx z = 0 := by
  have hd : n ≠ j := by
    rintro rfl
    have hu := mul_le_of_le_one_left (U.layer_bounds n hz).1.1.le
      (rpow_le_one (radius_pos n).le (radius_le n) R.α_pos.le)
    exact (not_le_of_gt hh) (hu.trans (le_mul_of_one_le_left
      (U.layer_bounds n hz).1.1.le (by linarith [R.height_one])))
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_ne j (n+i+1) with rfl|h
    · obtain ⟨h₁,h₂⟩ := U.test_high R n _ hz hh
      simp only [kept,Truncated.Test.mul,h₁,h₂,mul_zero,add_zero,true_and]
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    simp only [kept,Truncated.Test.mul,h₁,h₂,zero_mul,add_zero,true_and]

theorem discarded_support (hz : U.Values z) (hh : z ∉ U.crossingSet R n (n+i+1)) :
    (U.discarded R n i).value z = 0 ∧ (U.discarded R n i).dx z = 0 := by
  by_cases h : radius (n+i+1)^R.α*U.layer (n+i+1) z < R.height*U.layer n z
  · obtain ⟨h₁,h₂⟩ := U.test_low R n _ hz h
    simp [discarded,kept,Truncated.Test.mul,Truncated.Test.sub,h₁,h₂]
  have he : ¬ ∀ j, n ≤ j → j < n+i+1 →
      radius j^R.α*U.layer j z ≤ 2*R.height*U.layer n z :=
    fun hu => hh ⟨by omega,le_of_not_gt h,hu⟩
  push Not at he
  obtain ⟨j,hj,hj',hu⟩ := he
  obtain ⟨h₁,h₂⟩ := U.inactive R n i hz hj (by omega) hu
  simp [discarded,kept,Truncated.Test.mul,Truncated.Test.sub,h₁,h₂]
end Quadratic.Construction
end
end LSV.Calibration.CIR
