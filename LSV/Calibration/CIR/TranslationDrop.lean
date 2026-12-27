/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationVertical

/-!
# One-sided comparison of two conditional laws by their biased roots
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

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}


def incrementScale (r s : ℝ) := (r*s^2)^2

theorem incrementScale_pos (hr : 0 < r) (hs : 0 < s) : 0 < incrementScale r s := by
  unfold incrementScale
  positivity

theorem square_increment (hr : 0 < r) (hs : 0 < s) (a b : ℝ) :
    (r*s)⁻¹*|a^2-b^2| ≤ s*(a^2+b^2)+s/incrementScale r s*(a-b)^2 := by
  let e := r*s^2
  have he : 0 < e := by unfold e; positivity
  have hh : e*|a^2-b^2| ≤ e^2*(a^2+b^2)+(a-b)^2 := by
    rw [← abs_of_pos he,← abs_mul,abs_le,abs_of_pos he]
    constructor <;> nlinarith [sq_nonneg (e*a-(a-b)),sq_nonneg (e*b-(a-b)),
      sq_nonneg (e*a+(a-b)),sq_nonneg (e*b+(a-b)),sq_nonneg (e*(a-b))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2*s^3)
  convert hh using 1
  · unfold e
    field_simp
  · unfold e incrementScale
    field_simp

abbrev biasedRoot (z : ℝ × ℝ) (y : ℝ) := U.h.root .price (z,y)

theorem conditional_drop (hz : U.h.Fibre z) (hv : U.h.Fibre v)
    (hr : 0 < r) (hs : 0 < s) (hle : U.M z ≤ U.M v) (hcut : U.M z ≤ s⁻¹) :
    ∀ᵐ y ∂ray, U.h.conditional (z,y) - U.h.conditional (v,y) ≤
      (Iio r).indicator (fun w => U.h.conditional (z,w)) y +
      (s*(U.biasedRoot z y^2+U.biasedRoot v y^2) +
        s/incrementScale r s*(U.biasedRoot z y-U.biasedRoot v y)^2) := by
  have he := incrementScale_pos hr hs
  have hp := Physical.mean_pos U.h.p z
  have hq := Physical.mean_pos U.h.p v
  filter_upwards [hz.horizontal,hv.horizontal] with y hy hy'
  by_cases h : y < r
  · rw [indicator_of_mem (show y ∈ Iio r from h)]
    exact (sub_le_self _ (hv.nonnegative y)).trans (le_add_of_nonneg_right (by positivity))
  rw [indicator_of_notMem (show y ∉ Iio r from h),zero_add]
  have hu := le_of_not_gt h
  have ht := hr.trans_le hu
  have h₁ : U.h.conditional (z,y) = U.M z/y*U.biasedRoot z y^2 := by
    rw [biasedRoot,hy,M]
    field_simp
  have h₂ : U.h.conditional (v,y) = U.M v/y*U.biasedRoot v y^2 := by
    rw [biasedRoot,hy',M]
    field_simp
  have h₃ : U.M z/y ≤ (r*s)⁻¹ := by
    rw [mul_inv, mul_comm,← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hcut hr hu
  rw [h₁,h₂]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle ht.le) (sq_nonneg _)) _) ?_
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hp.le ht.le)).trans
    ((mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)).trans (square_increment hr hs _ _))
end Quadratic.Construction
end
end LSV.Calibration.CIR
