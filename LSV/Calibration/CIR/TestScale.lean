/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ZeroTests
import LSV.Calibration.CIR.SquaredBump

/-!
# Scale-independent size and derivative moment of a centered profile
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)


def dilate (δ : ℝ) (k : ℝ → ℝ) (x : ℝ) := k (δ⁻¹*x)/δ

theorem dilate_diff (δ : ℝ) (hc : ContDiff ℝ ∞ k) :
    deriv (dilate δ k) = fun x => deriv k (δ⁻¹*x)*δ⁻¹/δ := by
  funext x
  have hd := (hc.differentiable (by simp) (δ⁻¹*x)).hasDerivAt
  have hx : HasDerivAt (fun x => δ⁻¹*x) δ⁻¹ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul δ⁻¹
  exact ((hd.comp x hx).div_const δ).deriv

theorem dilate_mass (hδ : 0 < δ) (k : ℝ → ℝ) : (∫ x, dilate δ k x) = ∫ x, k x := by
  unfold dilate
  rw [integral_div,Measure.integral_comp_inv_mul_left,abs_of_pos hδ,smul_eq_mul]
  field_simp

theorem dilate_moment (hδ : 0 < δ) (hc : ContDiff ℝ ∞ k) :
    (∫ x, |deriv (dilate δ k) x| * |x|) = ∫ x, |deriv k x| * |x| := by
  rw [← dilate_mass hδ (fun x => |deriv k x| * |x|)]
  apply integral_congr_ae
  filter_upwards with x
  rw [dilate_diff _ hc]
  simp only [dilate,abs_div,abs_mul,abs_of_pos hδ]
  ring

theorem dilate_zero (Z : ZeroTest k 1 K) (hδ : 0 < δ) :
    ZeroTest (dilate δ k) δ K := by
  refine ⟨(Z.smooth.comp (contDiff_const.mul contDiff_id)).div_const δ,?_,
    (dilate_mass hδ _).trans Z.zero,?_,(dilate_moment hδ Z.smooth).le.trans Z.moment⟩
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    have hu : k (δ⁻¹*x) ≠ 0 := fun h => hx (by simp [dilate,h])
    have hh := abs_le.mpr (Z.support (subset_tsupport _ hu))
    rw [abs_mul,abs_inv,abs_of_pos hδ,inv_mul_le_iff₀ hδ,mul_one] at hh
    exact abs_le.mp hh
  · refine le_trans (le_of_eq ?_) Z.size
    rw [← dilate_mass hδ (fun x => |k x|)]
    simp only [dilate,abs_div,abs_of_pos hδ]

theorem dilate_kernel (hδ : 0 < δ) (hb : 0 < b) :
    dilate δ (kernel b) = kernel (δ*b) := by
  funext x
  have he : δ⁻¹*x/b = x/(δ*b) := by field_simp
  unfold dilate kernel scalarScaledBump
  rw [he]
  have := Fisher.normSq_pos
  field_simp

end Morrey

end
end LSV.Calibration.CIR
