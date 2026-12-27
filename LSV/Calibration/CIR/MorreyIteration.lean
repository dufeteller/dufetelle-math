/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyStep

/-!
# Iteration to a uniform spatial Hölder modulus
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}


theorem radius_power (hs : 1/2 ≤ s) (hh : 0 < h) (hd : |a-b| ≤ h/64) :
    |a-b| ^ s ≤ h^s / 4 := by
  refine (rpow_le_rpow (abs_nonneg _) hd (by linarith)).trans ?_
  rw [div_rpow hh.le (by norm_num)]
  refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
  have hl := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) hs
  rw [← sqrt_eq_rpow] at hl
  exact le_trans (by norm_num : (4:ℝ) ≤ √64) hl

def Modulus (U : Flow) (s K : ℝ) :=
  ∀ x ∈ space (1/8), ∀ y ∈ space (1/8), |U.u (0,x)-U.u (0,y)| ≤ K * |x-y|^s

theorem initial (U : Flow) (hs : s ≤ 1) :
    ∃ K, 0 ≤ K ∧ Modulus U s K := by
  obtain ⟨K,hk,h⟩ := U.bg.bound
  refine ⟨K,hk,fun x hx y hy => ?_⟩
  have hh : |x-y| ≤ 1 := abs_le.mpr
    ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hu : |U.u (0,x)-U.u (0,y)| ≤ K*|x-y| :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (U.dx 0 z).hasDerivWithinAt) (fun z _ => h _)
      (mem_univ y) (mem_univ x)
  by_cases he : x = y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  exact hu.trans (mul_le_mul_of_nonneg_left (by
    simpa using rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr he)) hh hs) hk)

variable (H : ∀ x ∈ space (1/8), ∀ y ∈ space (1/8), x < y →
  Budget U (y-x) x y (M*(y-x)^s))
include H

theorem improve (hs : 1/2 ≤ s) (hk : 0 ≤ K) (h : Modulus U s K) :
    Modulus U s (K/2+262150*M) := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with he|he
  · subst y
    simp [Real.zero_rpow (by linarith : s ≠ 0)]
  have hh := sub_pos.mpr he
  rw [abs_sub_comm x y,abs_of_pos hh]
  have hw : Icc x y ⊆ space (1/8) := Icc_subset_Icc hx.1 hy.2
  refine ((H x hx y hy he).reduce (K := K*((y-x)^s/4)) ?_).trans_eq (by ring)
  intro a ha b hb hd
  exact (h a (hw ha) b (hw hb)).trans (mul_le_mul_of_nonneg_left (radius_power hs hh hd) hk)

theorem iterate (hs : s ∈ Icc (1/2:ℝ) 1) (hm : 0 < M) :
    Modulus U s (524300*M) := by
  obtain ⟨K,hk,h⟩ := initial U hs.2
  have hu (n : ℕ) : Modulus U s (524300*M + K*(1/2)^n) := by
    induction n with
    | zero =>
      intro x hx y hy
      exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right
        (by simp; positivity) (by positivity))
    | succ n ih =>
      rw [show 524300*M + K*(1/2)^(n+1) =
        (524300*M + K*(1/2)^n)/2+262150*M by ring]
      exact improve H hs.1 (by positivity) ih
  intro x hx y hy
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul K).const_add (524300*M)
  rw [mul_zero,add_zero] at hh
  exact ge_of_tendsto (hh.mul_const (|x-y|^s)) (Eventually.of_forall fun n => hu n x hx y hy)

end Morrey

end
end LSV.Calibration.CIR
