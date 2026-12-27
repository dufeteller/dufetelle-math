/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedRecovery

/-!
# Weighted bounds for the directional derivative of one cutoff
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


theorem weightedDir_abs (hz : U.Values z) :
    |(U.weightedDir v a i).value z| = U.layer a z / U.layer i z * |v i| := by
  rw [U.weightedDir_value i v a hz,abs_mul,abs_of_pos
    (div_pos (U.layer_bounds a hz).1.1 (U.layer_bounds i hz).1.1),mul_comm]

theorem weightedDir_slope (he : |(U.weightedDir v a i).value z| * G ≤ H)
    (ha : |U.response a z| ≤ G) (hi : |U.response i z| ≤ G) :
    |(U.weightedDir v a i).dx z| ≤ 2*H := by
  rw [U.weightedDir_dx,abs_mul]
  have h := (abs_sub _ _).trans (add_le_add ha hi)
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by linarith)

theorem weightedCut_bound (hg : 0 ≤ G)
    (h₁ : |(U.weightedDir v a i).value z| * G ≤ H)
    (h₂ : |(U.weightedDir v a n).value z| * G ≤ H)
    (ha : |U.response a z| ≤ G) (hi : |U.response i z| ≤ G) (hn : |U.response n z| ≤ G) :
    |(U.weightedCut R n i v a).value z| * G ≤ Bin.K*(2*H) ∧
    |(U.weightedCut R n i v a).dx z| ≤ 8*Bin.K*H := by
  let W := (U.windowArg R n i).clipSlope
  let V := (U.weightedDir v a i).sub (U.weightedDir v a n)
  have hk := one_pos.trans_le Bin.K_one
  have hw : |W.value z| ≤ Bin.K := Truncated.clip_deriv _
  have hx : |W.dx z| ≤ Bin.K*(2*G) := by
    have hu : |(U.windowArg R n i).dx z| ≤ 2*G := by
      simp only [windowArg,Truncated.Test.sub,Truncated.Test.constant,logTest,sub_zero]
      exact (abs_sub _ _).trans ((add_le_add hi hn).trans_eq (two_mul _).symm)
    simp only [W,Truncated.Test.clipSlope,Truncated.Test.apply,abs_mul]
    exact mul_le_mul (Truncated.clip_twice _) hu (abs_nonneg _) hk.le
  have hv : |V.value z| * G ≤ 2*H := by
    unfold V Truncated.Test.sub
    exact (mul_le_mul_of_nonneg_right (abs_sub _ _) hg).trans (by rw [add_mul]; linarith only [h₁,h₂])
  have hd : |V.dx z| ≤ 4*H :=
    (abs_sub _ _).trans ((add_le_add (U.weightedDir_slope i v a h₁ ha hi)
      (U.weightedDir_slope n v a h₂ ha hn)).trans_eq (by ring))
  change |W.value z * V.value z| * G ≤ _ ∧ |W.dx z * V.value z + W.value z * V.dx z| ≤ _
  constructor
  · rw [abs_mul,mul_assoc]
    exact mul_le_mul hw hv (mul_nonneg (abs_nonneg _) hg) hk.le
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul hw hd (abs_nonneg _) hk.le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hv hk.le]

theorem window_slope (hi : |U.response i z| ≤ G) (hn : |U.response n z| ≤ G) :
    |(U.windowTest R n i).dx z| ≤ Bin.K*(2*G) := by
  have hg : |(U.windowArg R n i).dx z| ≤ 2*G := by
    simp only [windowArg,Truncated.Test.sub,Truncated.Test.constant,logTest,sub_zero]
    exact (abs_sub _ _).trans ((add_le_add hi hn).trans_eq (two_mul _).symm)
  rw [windowTest,Truncated.Test.apply,abs_mul]
  exact mul_le_mul (Truncated.clip_deriv _) hg (abs_nonneg _) (zero_le_one.trans Bin.K_one)
end Quadratic.Construction
end
end LSV.Calibration.CIR
