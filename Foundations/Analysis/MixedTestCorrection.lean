/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakMixedDivergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exchange of mixed currents with a price-dependent correction in the test. -/

open Filter MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

local notation "E" => (ℝ × ℝ)
local notation "dx" => ((1,0) : E)
local notation "dy" => ((0,1) : E)

private theorem test_line_derivative {v : E → ℝ} (hv : ContDiff ℝ 2 v) (L : ℝ → ℝ) (z : E) :
    HasLineDerivAt ℝ (fun x : E => L x.1 * v x) (L z.1 * fderiv ℝ v z dy) z dy := by
  have h := (hv.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt dy
  unfold HasLineDerivAt at *
  simpa only [Prod.fst_add,Prod.smul_fst,smul_zero,add_zero] using h.const_mul (L z.1)

/-- The price correction on the horizontal test becomes a drift correction
on the vertical current. Its continuity suffices since the integration by
parts involving this correction is in the second coordinate. -/
theorem integral_mixed_flux_partial_swap_corrected {F v : E → ℝ} {L : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) (hL : Continuous L) :
    (∫ z, fderiv ℝ F z dy * (fderiv ℝ v z dx + L z.1 * v z)) =
      ∫ z, (fderiv ℝ F z dx - L z.1 * F z) * fderiv ℝ v z dy := by
  have : Measure.IsAddHaarMeasure (volume : Measure E) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let G (z : E) := L z.1 * v z
  let D (z : E) := L z.1 * fderiv ℝ v z dy
  have hl := hL.comp (continuous_fst (Y := ℝ))
  have hg : Continuous G := hl.mul hv.continuous
  have hd : Continuous D := hl.mul ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hgc : HasCompactSupport G := hc.mul_left
  have hdc : HasCompactSupport D := (hc.fderiv_apply ℝ dy).mul_left
  have df (e : E) := (hF.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := e))
  have dv (e : E) := (hv.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := e))
  have i₁ : Integrable (fun z => fderiv ℝ F z dy * (L z.1 * v z)) volume :=
    ((df dy).mul hg).integrable_of_hasCompactSupport (μ := volume) hgc.mul_left
  have i₂ : Integrable (fun z => F z * D z) volume :=
    (hF.continuous.mul hd).integrable_of_hasCompactSupport (μ := volume) hdc.mul_left
  have hi : (∫ z, F z * D z) = -(∫ z, fderiv ℝ F z dy * G z) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := dy) (f := F)
      (f' := fun z => fderiv ℝ F z dy) (g := G) (g' := D) i₁ i₂
      ((hF.continuous.mul hg).integrable_of_hasCompactSupport hgc.mul_left)
      (fun z _ => (hF.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt dy)
      (fun z _ => test_line_derivative hv L z)
  have ii (e e' : E) : Integrable (fun z => fderiv ℝ F z e * fderiv ℝ v z e') volume :=
    ((df e).mul (dv e')).integrable_of_hasCompactSupport
      (μ := volume) (hc.fderiv_apply ℝ e').mul_left
  simp_rw [mul_add,sub_mul,show ∀ z : E, L z.1 * F z * fderiv ℝ v z dy = F z * D z from
    fun z => by unfold D; ring]
  dsimp only [G] at hi
  rw [integral_add (ii dy dx) i₁,integral_sub (ii dx dy) i₂,
    integral_mixed_flux_partial_swap hF hv hc,hi,sub_neg_eq_add]

end DufetelleMath.Analysis
