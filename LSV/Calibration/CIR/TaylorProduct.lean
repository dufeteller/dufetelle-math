/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ZeroTests

/-!
# Control of the density and coefficient products at a relative scale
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

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

variable (H : Elliptic f T) {e : ℝ}


def charge (H : Elliptic f T) (s C L : ℝ) :=
  H.hi*C + (H.K:ℝ)*√T + ((H.K:ℝ)*C + L*(√T)^s)

theorem product (ht : t ∈ Ioc 0 T) (h : SmoothDate f s L t)
    (hL : 0 ≤ L) (hs : s ∈ Ioo (0:ℝ) 1) (hC : 0 < C) (hB : 0 < B)
    (hr' : r ≤ √T) (he : e ∈ Ioc (0:ℝ) 1)
    (hx : 0 < q (t,x)) (hb : q (t,x) ≤ B)
    (hi : ∀ y, |x-y| ≤ r*e → |q (t,y)-q (t,x)| ≤ C*B*e^s) :
    (∀ y, |x-y| ≤ r*e → |f (t,y)*q (t,y) - f (t,x)*q (t,x)| ≤ charge H s C L * B * e^s) ∧
    ∃ l, ∀ y, |x-y| ≤ r*e →
      |(f (t,y)-f (t,x))*q (t,y) - (x-y)*l| ≤ |x-y| * (charge H s C L * B * e^s) := by
  have ht' := Ioc_subset_Icc_self ht
  have hp := H.positive.trans_le ((H.bounds _ ht' x).1.trans (H.bounds _ ht' x).2)
  have he' := he.1
  have he₁ : e ≤ e^s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he.1 he.2 hs.2.le
  have hl (y : ℝ) : |f (t,y)-f (t,x)| ≤ H.K*|x-y| := by
    simpa only [Real.dist_eq,abs_sub_comm y x] using (H.lip t ht').dist_le_mul y x
  constructor
  · intro y hy
    rw [show f (t,y)*q (t,y) - f (t,x)*q (t,x) =
        f (t,y)*(q (t,y)-q (t,x)) + (f (t,y)-f (t,x))*q (t,x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (H.positive.trans_le (H.bounds _ ht' y).1),abs_of_pos hx]
    have h₁ := mul_le_mul (H.bounds _ ht' y).2 (hi y hy) (abs_nonneg _) hp.le
    have h₂ := mul_le_mul ((hl y).trans (mul_le_mul_of_nonneg_left
      (hy.trans (mul_le_mul hr' he₁ he.1.le (sqrt_nonneg _))) H.K.coe_nonneg)) hb hx.le
      (by positivity)
    refine (add_le_add h₁ h₂).trans ?_
    unfold charge
    linarith only [show 0 ≤ ((H.K:ℝ)*C + L*(√T)^s)*B*e^s by positivity]
  obtain ⟨l,hl'⟩ := h.taylor hL hs.1 x
  refine ⟨-l*q (t,x),fun y hy => ?_⟩
  rw [show (f (t,y)-f (t,x))*q (t,y) - (x-y)*(-l*q (t,x)) =
    (f (t,y)-f (t,x))*(q (t,y)-q (t,x)) + (f (t,y)-f (t,x)-l*(y-x))*q (t,x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hx]
  have h₁ := mul_le_mul (hl y) (hi y hy) (abs_nonneg _) (by positivity)
  have hu : |x-y|^s ≤ (√T)^s * e^s := by
    rw [← Real.mul_rpow (sqrt_nonneg _) he.1.le]
    exact rpow_le_rpow (abs_nonneg _) (hy.trans (mul_le_mul_of_nonneg_right hr' he.1.le)) hs.1.le
  have h₂ := mul_le_mul ((hl' y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hL) (abs_nonneg _))) hb hx.le (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  unfold charge
  linarith only [show 0 ≤ |x-y| * ((H.hi*C + (H.K:ℝ)*√T)*B*e^s) by positivity]

end Morrey

end
end LSV.Calibration.CIR
