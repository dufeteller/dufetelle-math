/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integral Taylor remainders under translation-invariant measures -/

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LSV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Remainder after subtracting the constant, linear and quadratic terms. -/
noncomputable def translationTaylorRemainder (f : E → ℝ) (v x : E) : ℝ :=
  f (x + v) - f x - fderiv ℝ f x v - fderiv ℝ (fderiv ℝ f) x v v / 2

theorem translationTaylorRemainder_integral (f : E → ℝ)
    (hf : ContDiff ℝ 3 f) (v x : E) :
    translationTaylorRemainder f v x =
      (∫ u in (0 : ℝ)..1, (1 - u)^2 *
        iteratedFDeriv ℝ 3 f (x + u • v) (fun _ => v)) / 2 := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := v) (n := 2) (fun _ _ => hf.contDiffAt)
  norm_num [Finset.sum_range_succ, iteratedFDeriv_two_apply, smul_eq_mul] at ht
  unfold translationTaylorRemainder
  linarith

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ν : Measure E} [SFinite ν] [ν.IsAddRightInvariant]

/-- Retaining the Taylor weight gives the factor 1/6. -/
theorem translationTaylorRemainder_L1 (f : E → ℝ)
    (hf : ContDiff ℝ 3 f) (hi : Integrable (iteratedFDeriv ℝ 3 f) ν)
    (v : E) :
    Integrable (translationTaylorRemainder f v) ν ∧
    (∫x, |translationTaylorRemainder f v x| ∂ν) ≤
      ‖v‖^3/6 * ∫x, ‖iteratedFDeriv ℝ 3 f x‖ ∂ν := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let J : ℝ × E → ℝ := fun w => ‖iteratedFDeriv ℝ 3 f (w.2+w.1 • v)‖
  let G : ℝ × E → ℝ := fun w => (1-w.1)^2 *
    iteratedFDeriv ℝ 3 f (w.2+w.1 • v) (fun _ => v)
  have hD : Continuous (iteratedFDeriv ℝ 3 f) :=
    hf.continuous_iteratedFDeriv (m:=3) (by norm_num)
  have hJc : Continuous J := by dsimp [J]; fun_prop
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hJi : Integrable J (μ.prod ν) := by
    apply (integrable_prod_iff hJc.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ (fun u => hi.norm.comp_add_right (u • v))
    · have he (u : ℝ) : (∫x, ‖J (u,x)‖ ∂ν) = ∫x, ‖iteratedFDeriv ℝ 3 f x‖ ∂ν := by
        simp only [J, norm_norm]
        exact integral_add_right_eq_self (μ:= ν)
          (fun x => ‖iteratedFDeriv ℝ 3 f x‖) (u • v)
      simp_rw [he]
      exact integrable_const _
  let K : ℝ × E → ℝ := fun w => (1 - w.1)^2 * J w
  have hfactor : ∀ᵐ w ∂μ.prod ν, ‖(1 - w.1)^2‖ ≤ (1 : ℝ) := by
    have hu : ∀ᵐ u ∂μ, u ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (ν := ν)).ae hu] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hw.1, hw.2]
  have hfm : AEStronglyMeasurable (fun w : ℝ × E => (1 - w.1)^2) (μ.prod ν) :=
    ((continuous_const.sub continuous_fst).pow 2).aestronglyMeasurable
  have hKi : Integrable K (μ.prod ν) := by
    simpa only [K, mul_comm] using hJi.mul_bdd hfm hfactor
  have hbound : ∀ w, ‖G w‖ ≤ ‖v‖^3 * K w := by
    intro w
    have hd := (iteratedFDeriv ℝ 3 f (w.2 + w.1 • v)).le_opNorm (fun _ => v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
    rw [show ‖G w‖ = (1 - w.1)^2 *
      ‖iteratedFDeriv ℝ 3 f (w.2 + w.1 • v) (fun _ => v)‖ by
      simp only [G, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (1 - w.1))]]
    calc
      _ ≤ (1 - w.1)^2 * (J w * ‖v‖^3) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ = ‖v‖^3 * K w := by simp only [K]; ring
  have hGi : Integrable G (μ.prod ν) :=
    (hKi.const_mul (‖v‖^3)).mono' hGc.aestronglyMeasurable (ae_of_all _ hbound)
  have he (x : E) : translationTaylorRemainder f v x =
      (∫u, G (u,x) ∂μ)/2 := by
    rw [translationTaylorRemainder_integral f hf]
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hRi : Integrable (translationTaylorRemainder f v) ν := by
    have h := hGi.integral_prod_right.div_const 2
    simpa only [←he] using h
  refine ⟨hRi, ?_⟩
  have hp (x : E) : |translationTaylorRemainder f v x| ≤
      (∫u, ‖G (u,x)‖ ∂μ)/2 := by
    rw [he, abs_div]
    norm_num
    exact div_le_div_of_nonneg_right (by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => G (u,x)))
      (by norm_num)
  have hI := integral_mono hRi.abs (hGi.swap.integral_norm_prod_left.div_const 2) hp
  have hweight : (∫ u, (1 - u)^2 ∂μ) = 1 / 3 := by
    change (∫ u in Ioc (0 : ℝ) 1, (1 - u)^2) = 1 / 3
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hh := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^2) (1 : ℝ)
      (a := 0) (b := 1)
    rw [hh, integral_pow]
    norm_num
  have hj : (∫ w, K w ∂μ.prod ν) = (∫ x, ‖iteratedFDeriv ℝ 3 f x‖ ∂ν) / 3 := by
    rw [integral_prod _ hKi]
    have hshift (u : ℝ) : (∫ x : E, J (u,x) ∂ν) = ∫ x, ‖iteratedFDeriv ℝ 3 f x‖ ∂ν :=
      integral_add_right_eq_self (μ := ν)
        (fun x => ‖iteratedFDeriv ℝ 3 f x‖) (u • v)
    simp only [K, integral_const_mul, hshift, integral_mul_const, hweight]
    ring
  have hGnorm := integral_mono_ae hGi.norm (hKi.const_mul (‖v‖^3)) (ae_of_all _ hbound)
  rw [integral_const_mul, hj] at hGnorm
  change (∫x, |translationTaylorRemainder f v x| ∂ν) ≤
    ∫x, (∫u, ‖G (u,x)‖ ∂μ)/2 ∂ν at hI
  rw [integral_div, ← integral_integral_swap hGi.norm, ← integral_prod _ hGi.norm] at hI
  exact hI.trans (by nlinarith)

end LSV
