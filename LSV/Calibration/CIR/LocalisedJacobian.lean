/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedSecond

/-!
# Spatial variation of the coefficients at a fixed top scale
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

variable (a : ℕ)

variable {G : ℝ}


def jacobianFee (P : Parameters) (j : ℕ) :=
  directionFee P j + secondFee P j j

theorem jacobianFee_pos (P : Parameters) (j : ℕ) : 0 < jacobianFee P j := by
  have := one_pos.trans_le (directionFee_bounds P j).1
  have := one_pos.trans_le Bin.K_one
  unfold jacobianFee secondFee
  positivity

theorem direction_at (hz : U.Values z) (hg : 0 ≤ G)
    (hv : ∀ l, n ≤ l → l ≤ j → U.layer j z/U.layer l z*|v l| * G ≤ H)
    (ha : a ≤ j) (hl : n ≤ i) (hi : i ≤ j) :
    |(U.weightedDir v a i).value z| * G ≤ Truncated.compareCost P.ν*H := by
  obtain ⟨Q,_,_,hL,_⟩ := hz.profile
  have h := (Truncated.compare_layers Q ha).1
  rw [hL,hL] at h
  rw [U.weightedDir_abs i v a hz]
  have hc := Truncated.compare_pos P.ν
  have he := div_le_div_of_nonneg_right h (U.layer_bounds i hz).1.1.le
  rw [mul_div_assoc] at he
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (abs_nonneg _)) hg).trans
    (by rw [mul_assoc (Truncated.compareCost _),mul_assoc (Truncated.compareCost _)]; exact mul_le_mul_of_nonneg_left (hv i hl hi) hc.le)

theorem diffMass_slope (hz : U.Values z) (hh : 0 ≤ H)
    (hs : ∀ l, l ≤ j → |U.response l z| ≤ U.slopeLimit j z)
    (hv : ∀ l, n ≤ l → l ≤ j →
      U.layer j z/U.layer l z*|v l| * U.slopeLimit j z ≤ H)
    (hn : n+1 ≤ j) (hi : n+i ≤ j) :
    |(U.diffMass R n i v).dx z| ≤ jacobianFee P j * (Truncated.compareCost P.ν*H) := by
  have he (l : ℕ) := U.direction_at n l v (n+i) hz (sqrt_nonneg _) hv hi
  have hc := Truncated.compare_pos P.ν
  have ht := mul_nonneg hc.le hh
  have hm := he (n+i) (by omega) hi
  rw [U.weightedDir_abs _ _ _ hz,div_self (U.layer_bounds _ hz).1.1.ne',one_mul] at hm
  have hk := U.kept_slope R n i hz hs hn hi
  have hb := (U.weightedPartial_bound R n i v (n+i) hz ht hs he
    hn hi hi).2
  simp only [diffMass,Truncated.Test.plus,Truncated.Test.mul,Truncated.Test.constant,zero_mul,zero_add]
  apply (abs_add_le ..).trans
  rw [abs_mul,jacobianFee,add_mul]
  apply add_le_add
  · have hp := productFee_pos P i
    refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hm hp.le).trans (mul_le_mul_of_nonneg_right
      ((directionFee_bounds P j).2.2 i (by omega)) ht)
  have hd := one_pos.trans_le (directionFee_bounds P j).1
  have hh' := one_pos.trans_le Bin.K_one
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ ht)
  unfold secondFee
  gcongr
  omega

theorem diffIncrement_off (hz : U.Values z) (hh : ¬ U.insideWindow R n i z) :
    (U.diffIncrement R n i v).dx z = 0 := by
  unfold insideWindow at hh
  push Not at hh
  obtain ⟨j,h₁,h₂,h₃⟩ := hh
  have he (l : ℕ) (hl : j ≤ n+l) : (U.diffMass R n l v).dx z = 0 := by
    obtain ⟨ha,hb⟩ := U.inactive R n l hz h₁ hl h₃
    have hc := (U.weightedPartial_off R n l v (n+l) hz h₁ hl h₃).1
    simp only [diffMass,Truncated.Test.plus,Truncated.Test.mul,ha,hb,hc,mul_zero,add_zero]
  by_cases h : i = 0
  · rw [diffIncrement,ite_eq_left h]
    exact sub_eq_zero.mpr (he (i+1) (by omega))
  simp only [diffIncrement,h,ite_false,Truncated.Test.sub,he i h₂,he (i+1) (by omega),sub_zero]
end Quadratic.Construction
end
end LSV.Calibration.CIR
