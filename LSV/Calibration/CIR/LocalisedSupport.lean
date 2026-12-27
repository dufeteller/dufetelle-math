/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedDerivative

/-!
# Support of first derivatives in all logarithmic mass directions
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

variable (v : ℕ → ℝ)

theorem partial_low (hz : U.Values z) (h : radius i^R.α*U.layer i z < R.height*U.layer n z) :
    (U.windowTest R n i).value z = 1 ∧ U.windowPartial R n i v z = 0 := by
  have hh : (U.windowArg R n i).value z < 0 := by
    rw [U.windowArg_eq R n i hz]
    exact sub_neg.mpr (log_lt_log
      (mul_pos (rpow_pos_of_pos (radius_pos i) _) (U.layer_bounds i hz).1.1) h)
  obtain ⟨hl,hd⟩ := Truncated.clip_low hh
  exact ⟨hl,by simp only [windowPartial,hd,zero_mul]⟩

theorem partial_high (hz : U.Values z) (h : 2*R.height*U.layer n z < radius i^R.α*U.layer i z) :
    (U.windowTest R n i).value z = 0 ∧ U.windowPartial R n i v z = 0 := by
  have hn := mul_pos R.height_pos (U.layer_bounds n hz).1.1
  rw [mul_assoc] at h
  have hh : log 2 < (U.windowArg R n i).value z := by
    rw [U.windowArg_eq R n i hz,lt_sub_iff_add_lt,← log_mul two_pos.ne' hn.ne']
    exact log_lt_log (mul_pos two_pos hn) h
  obtain ⟨hl,hd⟩ := Truncated.clip_high hh
  exact ⟨hl,by simp only [windowPartial,hd,zero_mul]⟩

theorem partial_off (hz : U.Values z) (hj : n ≤ j) (hi : j ≤ n+i)
    (hh : 2*R.height*U.layer n z < radius j^R.α*U.layer j z) :
    (U.kept R n i).value z = 0 ∧ U.keptPartial R n v i z = 0 := by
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
    · obtain ⟨h₁,h₂⟩ := U.partial_high R n _ v hz hh
      simp only [kept,keptPartial,Truncated.Test.mul,h₁,h₂,mul_zero,add_zero,true_and]
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    simp only [kept,keptPartial,Truncated.Test.mul,h₁,h₂,zero_mul,add_zero,true_and]

theorem partial_stable (hz : U.Values z) (hh : z ∉ U.crossingSet R n (n+i+1)) :
    U.keptPartial R n v (i+1) z = U.keptPartial R n v i z := by
  by_cases h : radius (n+i+1)^R.α*U.layer (n+i+1) z < R.height*U.layer n z
  · obtain ⟨h₁,h₂⟩ := U.partial_low R n _ v hz h
    simp [keptPartial,h₁,h₂]
  have he : ¬ ∀ j, n ≤ j → j < n+i+1 →
      radius j^R.α*U.layer j z ≤ 2*R.height*U.layer n z :=
    fun hu => hh ⟨by omega,le_of_not_gt h,hu⟩
  push Not at he
  obtain ⟨j,hj,hj',hu⟩ := he
  obtain ⟨h₁,h₂⟩ := U.partial_off R n i v hz hj (by omega) hu
  simp [keptPartial,h₁,h₂]
end Quadratic.Construction
end
end LSV.Calibration.CIR
