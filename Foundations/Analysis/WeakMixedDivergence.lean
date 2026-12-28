/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! The two placements of a smooth mixed current give the same weak divergence. -/

open Filter MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.Analysis

private abbrev e₁ : ℝ × ℝ := (1,0)
private abbrev e₂ : ℝ × ℝ := (0,1)

private theorem hasCompactSupport_slice_first {F : ℝ × ℝ → ℝ} (h : HasCompactSupport F) (y : ℝ) :
    HasCompactSupport (fun x => F (x,y)) := by
  apply (h.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (h.image continuous_fst).isClosed
  intro x hx
  by_contra hn
  exact hx (image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x,y),h,rfl⟩))

private theorem hasCompactSupport_slice_second {F : ℝ × ℝ → ℝ} (h : HasCompactSupport F) (x : ℝ) :
    HasCompactSupport (fun y => F (x,y)) := by
  apply (h.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (h.image continuous_snd).isClosed
  intro y hy
  by_contra hn
  exact hy (image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x,y),h,rfl⟩))

private theorem integral_partial_first_eq_zero {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    (∫ z, fderiv ℝ F z e₁) = 0 := by
  let D (z : ℝ × ℝ) := fderiv ℝ F z e₁
  have hD : Continuous D := (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : HasCompactSupport D := hFc.fderiv_apply ℝ e₁
  change (∫ z, D z ∂(volume.prod volume)) = 0
  rw [integral_prod_symm D (hD.integrable_of_hasCompactSupport hc)]
  have he (y : ℝ) : (∫ x, D (x,y)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable ?_
      ((hD.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_slice_first hc y))
      ((hF.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_slice_first hFc y))
    intro x
    exact ((hF.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))
  simp [he]

private theorem integral_partial_second_eq_zero {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    (∫ z, fderiv ℝ F z e₂) = 0 := by
  let D (z : ℝ × ℝ) := fderiv ℝ F z e₂
  have hD : Continuous D := (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : HasCompactSupport D := hFc.fderiv_apply ℝ e₂
  change (∫ z, D z ∂(volume.prod volume)) = 0
  rw [integral_prod D (hD.integrable_of_hasCompactSupport hc)]
  have he (x : ℝ) : (∫ y, D (x,y)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable ?_
      ((hD.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (hasCompactSupport_slice_second hc x))
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (hasCompactSupport_slice_second hFc x))
    intro y
    exact ((hF.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))
  simp [he]

/-- The factor divergence of the price derivative and the price divergence
of the factor derivative give the same functional on compact smooth tests. -/
theorem integral_mixed_flux_partial_swap {F φ : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ z, fderiv ℝ F z (1,0) * fderiv ℝ φ z (0,1)) =
      ∫ z, fderiv ℝ F z (0,1) * fderiv ℝ φ z (1,0) := by
  let X (z : ℝ × ℝ) := fderiv ℝ φ z e₁
  let Y (z : ℝ × ℝ) := fderiv ℝ φ z e₂
  have hD : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hX : ContDiff ℝ 1 X := hD.clm_apply contDiff_const
  have hY : ContDiff ℝ 1 Y := hD.clm_apply contDiff_const
  have hXC : HasCompactSupport X := hc.fderiv_apply ℝ e₁
  have hYC : HasCompactSupport Y := hc.fderiv_apply ℝ e₂
  have he (a b : ℝ × ℝ) (z : ℝ × ℝ) :
      fderiv ℝ (fun x => fderiv ℝ φ x a) z b = fderiv ℝ (fderiv ℝ φ) z b a := by
    let P : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
    have H := P.hasFDerivAt.comp z (hD.differentiable (by norm_num) z).hasFDerivAt
    exact DFunLike.congr_fun H.fderiv b
  have hsym (z : ℝ × ℝ) : fderiv ℝ Y z e₁ = fderiv ℝ X z e₂ := by
    rw [show fderiv ℝ Y z e₁ = _ from he e₂ e₁ z,show fderiv ℝ X z e₂ = _ from he e₁ e₂ z]
    exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) e₁ e₂
  have hz₁ := integral_partial_first_eq_zero (hF.mul hY) hYC.mul_left
  have hz₂ := integral_partial_second_eq_zero (hF.mul hX) hXC.mul_left
  have hd (G : ℝ × ℝ → ℝ) (hG : ContDiff ℝ 1 G) (z b : ℝ × ℝ) :
      fderiv ℝ (fun x => F x*G x) z b =
        fderiv ℝ F z b*G z+F z*fderiv ℝ G z b := by
    have hh := ((hF.differentiable (by norm_num) z).hasFDerivAt.mul
      (hG.differentiable (by norm_num) z).hasFDerivAt).fderiv
    change fderiv ℝ (F * G) z b = _
    rw [hh]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have i₁ : Integrable (fun z => fderiv ℝ F z e₁*Y z) volume :=
    (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hY.continuous).integrable_of_hasCompactSupport
      hYC.mul_left
  have i₂ : Integrable (fun z => fderiv ℝ F z e₂*X z) volume :=
    (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hX.continuous).integrable_of_hasCompactSupport
      hXC.mul_left
  have i₃ : Integrable (fun z => F z*fderiv ℝ Y z e₁) volume :=
    (hF.continuous.mul ((hY.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hYC.fderiv_apply ℝ e₁).mul_left
  simp_rw [hd Y hY] at hz₁
  simp_rw [hd X hX,← hsym] at hz₂
  rw [integral_add i₁ i₃] at hz₁
  rw [integral_add i₂ i₃] at hz₂
  change (∫ z, fderiv ℝ F z e₁*Y z) = ∫ z, fderiv ℝ F z e₂*X z
  linarith only [hz₁,hz₂]

end DufetelleMath.Analysis
