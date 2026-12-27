/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TestDivergence
import LSV.Calibration.CIR.TaylorDates

/-!
# Cancellation against constants and first-order Taylor terms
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


structure ZeroTest (k : ℝ → ℝ) (δ K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  support : tsupport k ⊆ Icc (-δ) δ
  zero : (∫ x, k x) = 0
  size : (∫ x, |k x|) ≤ K
  moment : (∫ x, |deriv k x| *|x|) ≤ K

theorem cancelled {l F A G : ℝ → ℝ} (hl : Continuous l) (hk : tsupport l ⊆ Icc (-δ) δ)
    (hf : Continuous F) (ha : Continuous A) (hz : (∫ x, l x*A x) = 0)
    (hg : Integrable G) (hp : ∀ u, 0 ≤ G u)
    (hb : ∀ y, |x-y| ≤ δ → |l (x-y)| *|F y - A (x-y)| ≤ G (x-y)) :
    |∫ y, l (x-y)*F y| ≤ ∫ u, G u := by
  have hc : HasCompactSupport l := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans hk)
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun t => x-t
      invFun := fun t => x-t
      left_inv := fun _ => sub_sub_cancel _ _
      right_inv := fun _ => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  have hi : Integrable (fun y => l (x-y)*F y) :=
    ((hl.comp e.continuous).mul hf).integrable_of_hasCompactSupport (hc.comp_homeomorph e).mul_right
  have hi' : Integrable (fun u => l u * A u) :=
    (hl.mul ha).integrable_of_hasCompactSupport hc.mul_right
  rw [← sub_zero (∫ y, l (x-y)*F y),← hz,← integral_sub_left_eq_self (fun u => l u*A u) volume x,
    ← integral_sub hi (hi'.comp_sub_left x),← integral_sub_left_eq_self G volume x,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.comp_sub_left x) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  rcases le_or_gt |x-y| δ with h|h
  · exact hb y h
  have he : l (x-y) = 0 := image_eq_zero_of_notMem_tsupport fun h' => h.not_ge (abs_le.mpr (hk h'))
  rw [he,abs_zero,zero_mul]
  exact hp _

namespace ZeroTest

variable (Z : ZeroTest k δ K)
include Z

theorem compact : HasCompactSupport k :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans Z.support)

theorem bound {F : ℝ → ℝ} (hf : Continuous F) (hC : 0 ≤ C)
    (hb : ∀ y, |x-y| ≤ δ → |F y - F x| ≤ C) :
    |∫ y, k (x-y)*F y| ≤ K*C := by
  refine (cancelled (A := fun _ => F x) Z.smooth.continuous Z.support hf continuous_const
    (by rw [integral_mul_const,Z.zero,zero_mul])
    ((Z.smooth.continuous.integrable_of_hasCompactSupport Z.compact).abs.mul_const C)
    (fun u => mul_nonneg (abs_nonneg _) hC)
    (fun y h => mul_le_mul_of_nonneg_left (hb y h) (abs_nonneg _))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right Z.size hC

theorem first : (∫ x, deriv k x*x) = 0 := by
  have hc := (contDiff_infty_iff_deriv.mp Z.smooth).2.continuous
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hasDerivAt_id' x) (fun x _ => (Z.smooth.differentiable (by simp) x).hasDerivAt)
    ((continuous_id'.mul hc).integrable_of_hasCompactSupport Z.compact.deriv.mul_left)
    ((continuous_const.mul Z.smooth.continuous).integrable_of_hasCompactSupport Z.compact.mul_left)
    ((continuous_id'.mul Z.smooth.continuous).integrable_of_hasCompactSupport Z.compact.mul_left)
  simpa only [one_mul,mul_one,Z.zero,neg_zero,mul_comm] using he

theorem linear {F : ℝ → ℝ} (hf : Continuous F) (hC : 0 ≤ C) (l : ℝ)
    (hb : ∀ y, |x-y| ≤ δ → |F y - (x-y)*l| ≤ |x-y| *C) :
    |∫ y, deriv k (x-y)*F y| ≤ K*C := by
  have hc := (contDiff_infty_iff_deriv.mp Z.smooth).2.continuous
  have hi : Integrable (fun x => |deriv k x| *|x|) :=
    (hc.abs.mul continuous_id'.abs).integrable_of_hasCompactSupport Z.compact.deriv.abs.mul_right
  refine (cancelled (A := fun u => u*l) hc (tsupport_deriv_subset.trans Z.support) hf
    (continuous_id'.mul continuous_const) (by simp_rw [← mul_assoc]; rw [integral_mul_const,Z.first,zero_mul])
    (hi.mul_const C) (fun u => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC)
    (fun y h => ?_)).trans ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb y h) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right Z.moment hC

end ZeroTest

end Morrey

end
end LSV.Calibration.CIR
