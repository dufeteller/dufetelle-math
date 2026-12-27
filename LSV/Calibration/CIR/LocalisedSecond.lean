/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedWindow

/-!
# Iteration of the directional estimates with quadratic growth in the number of scales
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


def secondFee (P : Parameters) (j i : ℕ) :=
  4+(i:ℝ)*(12*Bin.K*directionFee P j)

theorem weightedPartial_bound (hz : U.Values z) (hh : 0 ≤ H)
    (hs : ∀ l, l ≤ j → |U.response l z| ≤ U.slopeLimit j z)
    (hv : ∀ l, n ≤ l → l ≤ j →
      |(U.weightedDir v a l).value z| * U.slopeLimit j z ≤ H)
    (hn : n+1 ≤ j) (hi : n+i ≤ j) (ha : a ≤ j) :
    |(U.weightedPartial R v n a i).value z| * U.slopeLimit j z ≤ productFee P i*H ∧
    |(U.weightedPartial R v n a i).dx z| ≤ secondFee P j i*H := by
  let G := U.slopeLimit j z
  have hg : 0 ≤ G := sqrt_nonneg _
  have hk := one_pos.trans_le Bin.K_one
  have hd := directionFee_bounds P j
  have hc := one_pos.trans_le hd.1
  have ht := stepLimit_pos P
  induction i with
  | zero =>
    have h₁ := hv _ (by omega) hn
    have h₂ := hv n le_rfl (by omega)
    simp only [weightedPartial,Truncated.Test.sub,productFee,secondFee,Nat.cast_zero,zero_mul,add_zero]
    constructor
    · refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hg).trans ?_
      rw [add_mul]; linarith only [h₁,h₂]
    exact (abs_sub _ _).trans ((add_le_add (U.weightedDir_slope _ v a h₁ (hs a ha) (hs _ hn))
      (U.weightedDir_slope _ v a h₂ (hs a ha) (hs n (by omega)))).trans_eq (by ring))
  | succ i ih =>
    let l := n+i+1
    have hl : l ≤ j := hi
    have hb := U.window_bound (z := z) R n l
    have he := U.window_slope R n l (hs _ hl) (hs n (by omega))
    have h₁ := U.kept_le R n i hz
    have h₂ := U.kept_slope R n i hz hs hn (by omega)
    obtain ⟨h₃,h₄⟩ := U.weightedCut_bound R n l v a hg
      (hv l (by unfold l; omega) hl) (hv n le_rfl (by omega)) (hs a ha) (hs _ hl) (hs n (by omega))
    obtain ⟨h₅,h₆⟩ := ih (by omega)
    simp only [weightedPartial,Truncated.Test.plus,Truncated.Test.mul]
    constructor
    · apply (mul_le_mul_of_nonneg_right (abs_add_le ..) hg).trans
      rw [add_mul,abs_mul,abs_mul,mul_assoc (|(U.kept R n i).value z|)]
      refine (add_le_add ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) hb) hg).trans h₅)
        (mul_le_mul h₁ h₃ (by positivity) ht.le)).trans_eq ?_
      rw [productFee,productFee,Nat.cast_succ]; ring
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) (abs_add_le ..)).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul]
    have h₇ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*Bin.K by positivity)
    have h₈ := mul_le_mul_of_nonneg_left h₃ (productFee_pos P i).le
    have h₉ := mul_le_mul_of_nonneg_right (hd.2.2 i (by omega)) (mul_nonneg hk.le hh)
    have h₁₀ := mul_le_mul_of_nonneg_right hd.2.1 (mul_nonneg hk.le hh)
    refine (add_le_add (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans h₆)
      (mul_le_mul_of_nonneg_left he (abs_nonneg _)))
      (add_le_add (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
        (mul_le_mul h₁ h₄ (abs_nonneg _) ht.le))).trans ?_
    rw [secondFee,secondFee,Nat.cast_succ]
    linarith only [h₇,h₈,h₉,h₁₀]
end Quadratic.Construction
end
end LSV.Calibration.CIR
