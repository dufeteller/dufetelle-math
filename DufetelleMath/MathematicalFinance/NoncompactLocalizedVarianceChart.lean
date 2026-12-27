/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.MomentErrorBounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fibre projection and the exact cutoff chart on a noncompact price band. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Fibre integration is a bounded map on square-integrable weighted
fields whenever the reciprocal factor weight is square integrable. The
base measure can be a time–price measure or a restriction to a price band. -/
theorem noncompact_weighted_fibreIntegral_lpNorm_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (q : Y → ℝ) {H : X × Y → ℝ} (hq : MemLp q 2 ν) (hH : MemLp H 2 (μ.prod ν)) :
    let P := fun x => ∫ y, q y * H (x,y) ∂ν
    (∀ᵐ x ∂μ, Integrable (fun y => q y * H (x,y)) ν) ∧
    MemLp P 2 μ ∧ lpNorm P 2 μ ≤ lpNorm q 2 ν * lpNorm H 2 (μ.prod ν) := by
  intro P
  have hqH : AEStronglyMeasurable (fun p => q p.2 * H p) (μ.prod ν) :=
    (hq.aestronglyMeasurable.comp_snd (μ := μ)).mul hH.aestronglyMeasurable
  have hP : AEStronglyMeasurable P μ := hqH.integral_prod_right'
  have hSq := hH.integrable_sq
  have hOuter := hSq.integral_prod_left
  have hSect : ∀ᵐ x ∂μ, MemLp (fun y => H (x,y)) 2 ν := by
    filter_upwards [hSq.prod_right_ae, hH.aestronglyMeasurable.prodMk_left] with x hi hm
    exact (memLp_two_iff_integrable_sq hm).2 hi
  have hIP : ∀ᵐ x ∂μ, Integrable (fun y => q y * H (x,y)) ν := by
    filter_upwards [hSect] with x h
    exact hq.integrable_mul h
  let C := ∫ y, (q y)^2 ∂ν
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hLocal : ∀ᵐ x ∂μ, (P x)^2 ≤ C * ∫ y, (H (x,y))^2 ∂ν := by
    filter_upwards [hSect] with x h
    have hu : |P x| ≤ Real.sqrt C * Real.sqrt (∫ y, (H (x,y))^2 ∂ν) := by
      apply (norm_integral_le_integral_norm (μ := ν) (fun y => q y * H (x,y))).trans ?_
      simpa only [Real.norm_eq_abs,abs_mul] using
        LSV.integral_abs_mul_le_sqrt ν q (fun y => H (x,y)) hq h
    have he : 0 ≤ ∫ y, (H (x,y))^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt he] at hs
  have hPSq : Integrable (fun x => (P x)^2) μ :=
    (hOuter.const_mul C).mono' (hP.pow 2) (hLocal.mono fun x hx => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (P x))] using hx)
  have hP₂ := (memLp_two_iff_integrable_sq hP).2 hPSq
  have hInt : (∫ x, (P x)^2 ∂μ) ≤ C * ∫ p, (H p)^2 ∂μ.prod ν := by
    rw [integral_prod _ hSq,← integral_const_mul]
    exact integral_mono_ae hPSq (hOuter.const_mul C) hLocal
  refine ⟨hIP,hP₂,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hP,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hq.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hH.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs]
  simp only [← one_div, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt hInt

/-- The polynomial factor weight of the noncompact chart has
square-integrable reciprocal above the half-dimension threshold. -/
theorem noncompact_polynomial_factor_reciprocal_memLp_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {β : ℝ} (hβ : (Module.finrank ℝ E : ℝ)/2 < β) :
    MemLp (fun y => ((1+‖y‖^2)^(β/2))⁻¹) 2 ν := by
  let q := fun y : E => ((1+‖y‖^2)^(β/2))⁻¹
  have hw (y : E) : 0 < 1+‖y‖^2 := by positivity
  have hc : Continuous (fun y : E => (1+‖y‖^2)^(β/2)) :=
    (continuous_const.add (continuous_norm.pow _)).rpow_const (fun y => Or.inl (hw y).ne')
  have hQ : Continuous q := hc.inv₀ (fun y => (Real.rpow_pos_of_pos (hw y) _).ne')
  apply (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).2
  have hInt := integrable_rpow_neg_one_add_norm_sq (μ := ν) (r := 2*β) (by linarith)
  convert hInt using 1
  funext y
  change (((1+‖y‖^2)^(β/2))⁻¹)^2 = (1+‖y‖^2)^(-(2*β)/2)
  rw [← Real.rpow_neg (hw y).le,← Real.rpow_natCast,← Real.rpow_mul (hw y).le]
  congr 1
  push_cast
  ring

/-- The horizontal marginal is controlled by the noncompact chart
norm on a price band or on a time–price band. -/
theorem noncompact_polynomial_weighted_fibreIntegral_lpNorm_le
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure X) [SFinite μ]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {β : ℝ} (hβ : (Module.finrank ℝ E : ℝ)/2 < β) {u : X × E → ℝ}
    (hu : MemLp (fun p => (1+‖p.2‖^2)^(β/2)*u p) 2 (μ.prod ν)) :
    let W := fun y : E => (1+‖y‖^2)^(β/2)
    let P := fun x => ∫ y, u (x,y) ∂ν
    (∀ᵐ x ∂μ, Integrable (fun y => u (x,y)) ν) ∧
      MemLp P 2 μ ∧ lpNorm P 2 μ ≤
        lpNorm (fun y => (W y)⁻¹) 2 ν *
          lpNorm (fun p => W p.2 * u p) 2 (μ.prod ν) := by
  intro W P
  have hQ := noncompact_polynomial_factor_reciprocal_memLp_two ν hβ
  have hWrapped : MemLp (fun p => W p.2 * u p) 2 (μ.prod ν) := hu
  have h := noncompact_weighted_fibreIntegral_lpNorm_le μ ν (fun y => (W y)⁻¹) hQ hWrapped
  have he (x : X) (y : E) : (W y)⁻¹ * (W y * u (x,y)) = u (x,y) := by
    rw [← mul_assoc,inv_mul_cancel₀ (show W y ≠ 0 by dsimp only [W]; positivity),one_mul]
  simpa only [he] using h

/-- The scalar denominator extends the active price marginal by one
outside the cutoff. The factor variables are integrated over the full
fibre. -/
noncomputable def noncompactLocalizedMomentDenominator
    {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (χ : X → ℝ)
    (u : X → Y → ℝ) (x : X) : ℝ :=
  1-χ x+χ x*(∫ y, u x y ∂ν)

/-- A convex cutoff mixture with one has a positive lower bound whenever
the marginal is bounded below where the cutoff is active. -/
theorem noncompactLocalizedMomentDenominator_lower
    {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {χ : X → ℝ}
    {u : X → Y → ℝ} {d : ℝ} (hd : 0 < d)
    (hχ : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hq : ∀ x, χ x ≠ 0 → d ≤ ∫ y, u x y ∂ν) :
    ∀ x, 0 < min 1 d ∧ min 1 d ≤ noncompactLocalizedMomentDenominator ν χ u x := by
  intro x
  refine ⟨lt_min zero_lt_one hd,?_⟩
  by_cases hz : χ x = 0
  · simp [noncompactLocalizedMomentDenominator,hz]
  · have h₀ := (hχ x).1
    have h₁ := (hχ x).2
    have hD := min_le_left (1:ℝ) d
    have hQ := (min_le_right (1:ℝ) d).trans (hq x hz)
    unfold noncompactLocalizedMomentDenominator
    calc
      _ = (1-χ x)*min 1 d+χ x*min 1 d := by ring
      _ ≤ (1-χ x)*1+χ x*(∫ y,u x y ∂ν) := add_le_add
        (mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left hQ h₀)
      _ = _ := by ring

/-- The localized return parameter is bounded by the original variance
contrast. It vanishes off the active price set, and at every positive
marginal fibre the recalibrated multiplier has unit conditional average. -/
theorem noncompactLocalizedMoment_exact
    {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {χ : X → ℝ}
    {u w : X → Y → ℝ} {K : Set X} {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (hχ : ∀ x ∈ K, χ x = 1)
    (hOff : ∀ x ∉ K, ∀ y, w x y = 0)
    (hBound : ∀ x, ∀ᵐ y ∂ν, |w x y| ≤ ε)
    (hInt : ∀ x, Integrable (u x) ν) (hNonneg : ∀ x, 0 ≤ᵐ[ν] u x)
    (hIntW : ∀ x, Integrable (fun y => w x y*u x y) ν)
    (hqK : ∀ x ∈ K, 0 < ∫ y, u x y ∂ν) :
    let q := fun x => ∫ y, u x y ∂ν
    let d := fun x => (∫ y,w x y*u x y ∂ν)/noncompactLocalizedMomentDenominator ν χ u x
    let m := fun x y => (1+w x y)/(1+d x)
    (∀ x, |d x| ≤ ε ∧ 0 < 1+d x) ∧
    (∀ x ∉ K, d x = 0 ∧ ∀ y, m x y = 1) ∧
    (∀ x, 0 < q x →
      (1+d x) = (∫ y,(1+w x y)*u x y ∂ν)/q x ∧
      (∫ y,m x y*u x y ∂ν) = q x) := by
  intro q d m
  let N := fun x => ∫ y,w x y*u x y ∂ν
  have hNOff : ∀ x ∉ K, N x = 0 := by
    intro x hx
    simp [N,hOff x hx]
  have hDp : ∀ x ∈ K, d x = N x/q x := by
    intro x hx
    simp [d,q,N,noncompactLocalizedMomentDenominator,hχ x hx]
  have hDO : ∀ x ∉ K, d x = 0 := by
    intro x hx
    change N x / _ = _
    rw [hNOff x hx,zero_div]
  have hAbs : ∀ x, |d x| ≤ ε := by
    intro x
    by_cases hx : x ∈ K
    · rw [hDp x hx,abs_div,abs_of_pos (hqK x hx)]
      apply (div_le_iff₀ (hqK x hx)).2
      calc
        |N x| ≤ ∫ y, |w x y*u x y| ∂ν := by
          simpa only [N,Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := ν) (fun y => w x y*u x y))
        _ ≤ ε * q x := by
          rw [← integral_const_mul]
          exact integral_mono_ae (hIntW x).abs ((hInt x).const_mul ε) (by
            filter_upwards [hBound x,hNonneg x] with y hw hu
            rw [abs_mul,abs_of_nonneg hu]
            exact mul_le_mul_of_nonneg_right hw hu)
    · simpa only [hDO x hx,abs_zero] using hε
  have hPos (x : X) : 0 < 1+d x := by
    have h := (abs_le.mp (hAbs x)).1
    linarith
  refine ⟨fun x => ⟨hAbs x,hPos x⟩,fun x hx => ⟨hDO x hx,fun y => by simp [m,hDO x hx,hOff x hx]⟩,
    fun x hx => ?_⟩
  have hTotal : (∫ y,(1+w x y)*u x y ∂ν) = q x+N x := by
    simp_rw [add_mul,one_mul]
    exact integral_add (hInt x) (hIntW x)
  have hReturn : 1+d x = (q x+N x)/q x := by
    by_cases hxK : x ∈ K
    · rw [hDp x hxK]
      field_simp
    · rw [hDO x hxK,hNOff x hxK,add_zero,add_zero,div_self hx.ne']
  refine ⟨hReturn.trans (congrArg (· / q x) hTotal.symm),?_⟩
  calc
    (∫ y,m x y*u x y ∂ν) = (∫ y,(1+w x y)*u x y ∂ν)/(1+d x) := by
      rw [← integral_div]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by dsimp only [m]; ring
    _ = q x := by
      rw [hTotal]
      apply (div_eq_iff (hPos x).ne').2
      rw [hReturn]
      field_simp

end DufetelleMath.MathematicalFinance
