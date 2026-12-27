/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TestScale

/-!
# Two centered families for the difference and derivative of a smoothed flux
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


def stepTest (a δ : ℝ) (x : ℝ) := a*(kernel (δ/2) x-kernel δ x)
def slopeTest (a δ : ℝ) (x : ℝ) := (a*δ)*deriv (kernel δ) x

theorem step_dilate (a : ℝ) (hδ : 0 < δ) :
    dilate δ (stepTest a 1) = stepTest a δ := by
  have he (b : ℝ) (hb : 0 < b) (x : ℝ) : kernel (δ*b) x = kernel b (δ⁻¹*x)/δ :=
    congrFun (dilate_kernel hδ hb).symm x
  funext x
  unfold dilate stepTest
  have h₁ := he 1 one_pos x
  have h₂ := he (1/2) (by norm_num) x
  rw [mul_one] at h₁
  rw [mul_one_div] at h₂
  rw [h₂,h₁]
  ring

theorem slope_dilate (a : ℝ) (hδ : 0 < δ) :
    dilate δ (slopeTest a 1) = slopeTest a δ := by
  have hh := dilate_kernel hδ one_pos
  rw [mul_one] at hh
  funext x
  unfold dilate slopeTest
  rw [← hh,dilate_diff _ (kernel_smooth 1)]
  field_simp

theorem step_profile (a : ℝ) :
    ContDiff ℝ ∞ (stepTest a 1) ∧ tsupport (stepTest a 1) ⊆ Icc (-1) 1 ∧
      (∫ x, stepTest a 1 x) = 0 := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  refine ⟨contDiff_const.mul ((kernel_smooth _).sub (kernel_smooth _)),?_,?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    have hu := image_eq_zero_of_notMem_tsupport (mt (@kernel_support 1 one_pos x) h)
    have hv : kernel (1/2) x = 0 := image_eq_zero_of_notMem_tsupport fun hx' =>
      h ((Icc_subset_Icc (by norm_num) (by norm_num)) (kernel_support hp hx'))
    exact hx (by simp only [stepTest,hu,hv,sub_zero,mul_zero])
  unfold stepTest
  rw [integral_const_mul,integral_sub (kernel_integrable hp) (kernel_integrable one_pos),
    kernel_mass hp,kernel_mass one_pos,sub_self,mul_zero]

theorem slope_profile (a : ℝ) :
    ContDiff ℝ ∞ (slopeTest a 1) ∧ tsupport (slopeTest a 1) ⊆ Icc (-1) 1 ∧
      (∫ x, slopeTest a 1 x) = 0 := by
  have hc := kernel_smooth 1
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hk := kernel_compact one_pos
  refine ⟨contDiff_const.mul hd,?_,?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    apply kernel_support one_pos
    exact tsupport_deriv_subset (subset_tsupport _ (fun h => hx (by simp [slopeTest,h])))
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hasDerivAt_const x (a*1)) (fun x _ => (hc.differentiable (by simp) x).hasDerivAt)
    ((continuous_const.mul hd.continuous).integrable_of_hasCompactSupport hk.deriv.mul_left)
    ((continuous_const.mul hc.continuous).integrable_of_hasCompactSupport hk.mul_left)
    ((continuous_const.mul hc.continuous).integrable_of_hasCompactSupport hk.mul_left)
  simpa [slopeTest] using he

theorem tests (a : ℝ) : ∃ K > 0, ∀ δ > 0,
    ZeroTest (stepTest a δ) δ K ∧ ZeroTest (slopeTest a δ) δ K := by
  let size (k : ℝ → ℝ) := max (∫ x, |k x|) (∫ x, |deriv k x| * |x|)
  let K := max 1 (max (size (stepTest a 1)) (size (slopeTest a 1)))
  have hh {k : ℝ → ℝ} (h : ContDiff ℝ ∞ k ∧ tsupport k ⊆ Icc (-1) 1 ∧
      (∫ x, k x) = 0) (he : size k ≤ K) : ZeroTest k 1 K :=
    ⟨h.1,h.2.1,h.2.2,(le_max_left _ _).trans he,(le_max_right _ _).trans he⟩
  refine ⟨K,lt_max_of_lt_left one_pos,fun δ hδ => ?_⟩
  rw [← step_dilate a hδ,← slope_dilate a hδ]
  exact ⟨dilate_zero (hh (step_profile a) ((le_max_left _ _).trans (le_max_right _ _))) hδ,
    dilate_zero (hh (slope_profile a) ((le_max_right _ _).trans (le_max_right _ _))) hδ⟩

end Morrey

end
end LSV.Calibration.CIR
