/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedTime

/-!
# Differentiating a product in a direction of logarithmic masses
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


def windowPartial (z : ℝ × ℝ) :=
  deriv Truncated.clip ((U.windowArg R n i).value z) * (v i-v n)

def keptPartial (n : ℕ) (v : ℕ → ℝ) : ℕ → Field
  | 0 => fun _ => v (n+1)-v n
  | i+1 => fun z =>
      keptPartial n v i z * (U.windowTest R n (n+i+1)).value z +
      (U.kept R n i).value z * U.windowPartial R n (n+i+1) v z

theorem windowPartial_meas (f : ℕ → Field) (h : ∀ j, Measurable (f j)) :
    Measurable (fun z => U.windowPartial R n i (fun j => f j z) z) :=
  ((measurable_deriv _).comp (U.windowArg R n i).measurable).mul ((h i).sub (h n))

theorem keptPartial_meas (f : ℕ → Field) (h : ∀ j, Measurable (f j)) :
    Measurable (fun z => U.keptPartial R n (fun j => f j z) i z) := by
  induction i with
  | zero => exact (h (n+1)).sub (h n)
  | succ i ih =>
    exact (ih.mul (U.windowTest R n _).measurable).add
      ((U.kept R n i).measurable.mul (U.windowPartial_meas R _ _ f h))

theorem partial_bound (hz : U.Values z) {L : ℝ}
    (hs : ∀ l, n ≤ l → l ≤ j → |v l| ≤ L)
    (hn : n+1 ≤ j) (hi : n+i ≤ j) :
    |U.keptPartial R n v i z| ≤ productFee P i*L := by
  have hk := one_pos.trans_le Bin.K_one
  have hq := stepLimit_pos P
  induction i with
  | zero =>
    simp only [keptPartial,productFee,Nat.cast_zero,zero_mul,add_zero]
    exact (abs_sub _ _).trans ((add_le_add (hs _ (by omega) hn)
      (hs _ le_rfl (by omega))).trans_eq (two_mul _).symm)
  | succ i ih =>
    let u := n+i+1
    have hu : u ≤ j := hi
    have hg : |v u - v n| ≤ 2*L :=
      (abs_sub _ _).trans ((add_le_add (hs _ (by unfold u; omega) hu)
        (hs _ le_rfl (by omega))).trans_eq (two_mul _).symm)
    have hv : |U.windowPartial R n u v z| ≤ Bin.K*(2*L) := by
      rw [windowPartial,abs_mul]
      exact mul_le_mul (Truncated.clip_deriv _) hg (abs_nonneg _) hk.le
    simp only [keptPartial]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
      (U.window_bound R n _)).trans (ih (by omega)))
      (mul_le_mul (U.kept_le R n i hz) hv (abs_nonneg _) hq.le)).trans_eq ?_
    rw [productFee,productFee,Nat.cast_succ]; ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
