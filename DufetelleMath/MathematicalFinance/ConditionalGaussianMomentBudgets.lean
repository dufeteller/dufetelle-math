/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SublinearMomentGrowth
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Quadratic moment estimates for the location, scale and curvature
coefficients of the conditional Gaussian score. -/

open Real MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Hölder's inequality for the stochastic integral divided by the
cumulative factor. The integrability conditions are precisely the
positive and inverse moment conditions used in the estimate. -/
theorem integral_sq_div_le_of_holder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X H : Ω → ℝ} {n q : ℝ} (hnq : n.HolderConjugate q)
    (hH : ∀ᵐ ω ∂μ, 0 < H ω)
    (hX : MemLp (fun ω => (X ω)^2) (ENNReal.ofReal n) μ)
    (hI : MemLp (fun ω => (H ω)⁻¹) (ENNReal.ofReal q) μ) :
    (∫ ω, (X ω)^2/H ω ∂μ) ≤
      (∫ ω, ((X ω)^2)^n ∂μ)^(1/n) * (∫ ω, ((H ω)⁻¹)^q ∂μ)^(1/q) := by
  simpa only [div_eq_mul_inv] using integral_mul_le_Lp_mul_Lq_of_nonneg hnq
    (ae_of_all _ fun ω => sq_nonneg (X ω)) (hH.mono fun ω h => inv_nonneg.mpr h.le) hX hI

private theorem abs_integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hI : Integrable (fun ω => (X ω)^2) μ) :
    (∫ ω, |X ω| ∂μ) ≤ Real.sqrt (∫ ω, (X ω)^2 ∂μ) := by
  have h2 : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hMem := (memLp_two_iff_integrable_sq hX).2 hI
  have hAbs : MemLp (fun ω => |X ω|) (ENNReal.ofReal 2) μ := by
    simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using hMem.norm
  have hOne : MemLp (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg h2
    (ae_of_all _ fun ω => abs_nonneg (X ω)) (ae_of_all _ fun _ => zero_le_one) hAbs hOne
  simpa only [mul_one,Real.rpow_two,sq_abs,Real.one_rpow,integral_const,
    probReal_univ,one_smul,one_pow,mul_one,← Real.sqrt_eq_rpow,Real.sqrt_one] using h

/-- The expected location and scale score coefficients are controlled
by the weighted quadratic budgets on their factor and Brownian terms. -/
theorem conditionalGaussian_location_scale_second_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A H U Z : Ω → ℝ} (hA : Measurable A) (hU : Measurable U) (hZ : Measurable Z)
    {c b ρ DU DZ DV : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hH : ∀ᵐ ω ∂μ, 0 < H ω ∧ b*H ω ≤ A ω)
    (hIU : Integrable (fun ω => (U ω)^2/H ω) μ)
    (hIZ : Integrable (fun ω => (Z ω)^2/H ω) μ)
    (hIV : Integrable (fun ω => (U ω)^2/(H ω)^2) μ)
    (hDU : (∫ ω, (U ω)^2/H ω ∂μ) ≤ DU)
    (hDZ : (∫ ω, (Z ω)^2/H ω ∂μ) ≤ DZ)
    (hDV : (∫ ω, (U ω)^2/(H ω)^2 ∂μ) ≤ DV) :
    let α := fun ω => (-U ω+ρ*Z ω)/(2*Real.sqrt (c*A ω))
    let β := fun ω => U ω/(2*A ω)
    Integrable (fun ω => (α ω)^2) μ ∧ Integrable (fun ω => (β ω)^2) μ ∧
    (∫ ω, (α ω)^2 ∂μ) ≤ (DU+ρ^2*DZ)/(2*c*b) ∧
    (∫ ω, (β ω)^2 ∂μ) ≤ DV/(4*b^2) := by
  let α := fun ω => (-U ω+ρ*Z ω)/(2*Real.sqrt (c*A ω))
  let β := fun ω => U ω/(2*A ω)
  let f := fun ω => (U ω)^2/H ω
  let g := fun ω => (Z ω)^2/H ω
  let v := fun ω => (U ω)^2/(H ω)^2
  let F := fun ω => (f ω+ρ^2*g ω)/(2*c*b)
  let G := fun ω => v ω/(4*b^2)
  have hF : Integrable F μ := (hIU.add (hIZ.const_mul (ρ^2))).div_const _
  have hG : Integrable G μ := hIV.div_const _
  have hEst : ∀ᵐ ω ∂μ, (α ω)^2 ≤ F ω ∧ (β ω)^2 ≤ G ω := by
    filter_upwards [hH] with ω h
    obtain ⟨hpos,hB⟩ := h
    have hA₀ : 0 < A ω := (mul_pos hb hpos).trans_le hB
    have hCA : 0 < c*A ω := mul_pos hc hA₀
    have hD : 0 < 2*c*b*H ω := by positivity
    have hD₂ : 0 < 4*b^2*(H ω)^2 := by positivity
    refine ⟨?_,?_⟩
    · change ((-U ω+ρ*Z ω)/(2*Real.sqrt (c*A ω)))^2 ≤
        ((U ω)^2/H ω+ρ^2*((Z ω)^2/H ω))/(2*c*b)
      rw [div_pow,mul_pow,Real.sq_sqrt hCA.le,
        show ((U ω)^2/H ω+ρ^2*((Z ω)^2/H ω))/(2*c*b) =
          ((U ω)^2+(ρ*Z ω)^2)/(2*c*b*H ω) by ring]
      have hN : (-U ω+ρ*Z ω)^2 ≤ 2*((U ω)^2+(ρ*Z ω)^2) := by
        nlinarith only [sq_nonneg (U ω+ρ*Z ω)]
      refine (div_le_div_of_nonneg_right hN (by positivity)).trans ?_
      rw [show (2*((U ω)^2+(ρ*Z ω)^2))/(2^2*(c*A ω)) =
        ((U ω)^2+(ρ*Z ω)^2)/(2*c*A ω) by ring]
      exact div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hD
        (by nlinarith only [mul_le_mul_of_nonneg_left hB hc.le])
    · change (U ω/(2*A ω))^2 ≤ ((U ω)^2/(H ω)^2)/(4*b^2)
      rw [div_pow,mul_pow,show ((U ω)^2/(H ω)^2)/(4*b^2) = (U ω)^2/(4*b^2*(H ω)^2) by ring]
      apply div_le_div_of_nonneg_left (sq_nonneg _) hD₂
      nlinarith only [pow_le_pow_left₀ (mul_nonneg hb.le hpos.le) hB 2]
  have hαM : Measurable α :=
    (hU.neg.add (hZ.const_mul ρ)).div ((Real.continuous_sqrt.measurable.comp (hA.const_mul c)).const_mul 2)
  have hβM : Measurable β := hU.div (hA.const_mul 2)
  have hα : Integrable (fun ω => (α ω)^2) μ :=
    hF.mono' (hαM.pow_const 2).aestronglyMeasurable (hEst.mono fun ω h => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h.1)
  have hβ : Integrable (fun ω => (β ω)^2) μ :=
    hG.mono' (hβM.pow_const 2).aestronglyMeasurable (hEst.mono fun ω h => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h.2)
  refine ⟨hα,hβ,(integral_mono_ae hα hF (hEst.mono fun _ h => h.1)).trans ?_,
    (integral_mono_ae hβ hG (hEst.mono fun _ h => h.2)).trans ?_⟩
  · have hAdd : (∫ ω, f ω+ρ^2*g ω ∂μ) =
      (∫ ω, f ω ∂μ)+(∫ ω, ρ^2*g ω ∂μ) := integral_add hIU (hIZ.const_mul _)
    change (∫ ω, (f ω+ρ^2*g ω)/(2*c*b) ∂μ) ≤ _
    rw [integral_div,hAdd,integral_const_mul]
    exact div_le_div_of_nonneg_right (add_le_add hDU (mul_le_mul_of_nonneg_left hDZ (sq_nonneg _))) (by positivity)
  · change (∫ ω, v ω/(4*b^2) ∂μ) ≤ _
    rw [integral_div]
    exact div_le_div_of_nonneg_right hDV (by positivity)

/-- The normalized second mean derivative has the curvature budget
obtained by Cauchy–Schwarz from the weighted Brownian quadratic term. -/
theorem conditionalGaussian_curvature_first_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A H Q : Ω → ℝ} (hA : Measurable A) (hQ : Measurable Q)
    {c b ρ DQ : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hH : ∀ᵐ ω ∂μ, 0 < H ω ∧ b*H ω ≤ A ω)
    (hIQ : Integrable (fun ω => (Q ω)^2/H ω) μ)
    (hDQ : (∫ ω, (Q ω)^2/H ω ∂μ) ≤ DQ) :
    let γ := fun ω => -ρ*Q ω/(4*Real.sqrt (c*A ω))
    Integrable (fun ω => |γ ω|) μ ∧
    (∫ ω, |γ ω| ∂μ) ≤ |ρ|/(4*Real.sqrt (c*b))*Real.sqrt DQ := by
  let γ := fun ω => -ρ*Q ω/(4*Real.sqrt (c*A ω))
  let C := (ρ^2/(16*c*b))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hγM : Measurable γ :=
    (hQ.const_mul (-ρ)).div ((Real.continuous_sqrt.measurable.comp (hA.const_mul c)).const_mul 4)
  have hMeas : AEStronglyMeasurable γ μ := hγM.aestronglyMeasurable
  have hEst : ∀ᵐ ω ∂μ, (γ ω)^2 ≤ C*((Q ω)^2/H ω) := by
    filter_upwards [hH] with ω h
    obtain ⟨hpos,hB⟩ := h
    have hCA : 0 < c*A ω := mul_pos hc ((mul_pos hb hpos).trans_le hB)
    have hD : 0 < 16*c*b*H ω := by positivity
    change (-ρ*Q ω/(4*Real.sqrt (c*A ω)))^2 ≤ C*((Q ω)^2/H ω)
    simp only [div_pow,mul_pow,Real.sq_sqrt hCA.le]
    calc
      _ = ρ^2*(Q ω)^2/(16*c*A ω) := by ring
      _ ≤ ρ^2*(Q ω)^2/(16*c*b*H ω) := by
        apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hD
        nlinarith only [mul_le_mul_of_nonneg_left hB hc.le]
      _ = _ := by dsimp only [C]; ring
  have hI : Integrable (fun ω => (γ ω)^2) μ :=
    (hIQ.const_mul C).mono' (hMeas.pow 2) (hEst.mono fun ω h => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hL : Integrable (fun ω => |γ ω|) μ := by
    simpa only [Real.norm_eq_abs] using ((memLp_two_iff_integrable_sq hMeas).2 hI).norm.integrable (by norm_num)
  refine ⟨hL,(abs_integral_le_sqrt_integral_sq μ hMeas hI).trans ?_⟩
  have h := integral_mono_ae hI (hIQ.const_mul C) hEst
  rw [integral_const_mul] at h
  refine (Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left hDQ hC))).trans_eq ?_
  rw [Real.sqrt_mul hC]
  congr 1
  dsimp only [C]
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs,
    show 16*c*b = 4^2*(c*b) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
/-- Hölder bounds the stopped Itô moment source with exactly the
exponents (n) and (n/(n-1)) of the even-moment argument. -/
theorem integral_rpow_mul_le_even_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X V : Ω → ℝ} (hX : Measurable X) (hV : Measurable V) {n : ℝ} (hn : 1 < n)
    (hV₀ : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hXn : Integrable (fun ω => |X ω|^(2*n)) μ) (hVn : Integrable (fun ω => (V ω)^n) μ) :
    (∫ ω, |X ω|^(2*n-2)*V ω ∂μ) ≤
      (∫ ω, (V ω)^n ∂μ)^(1/n) * (∫ ω, |X ω|^(2*n) ∂μ)^(1-1/n) := by
  let q := n/(n-1)
  let W := fun ω => |X ω|^(2*n-2)
  have hnq : n.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hn).2 rfl
  have hn₀ := zero_lt_one.trans hn
  have he : (2*n-2)*q = 2*n := by
    dsimp only [q]
    field_simp [sub_ne_zero.mpr hn.ne']
  have hq : 1/q = 1-1/n := by
    dsimp only [q]
    field_simp [hn₀.ne']
  have hW₀ (ω : Ω) : 0 ≤ W ω := Real.rpow_nonneg (abs_nonneg _) _
  have hW (ω : Ω) : (W ω)^q = |X ω|^(2*n) := by
    rw [show W ω = |X ω|^(2*n-2) from rfl,← Real.rpow_mul (abs_nonneg _),he]
  have hVM : MemLp V (ENNReal.ofReal n) μ := by
    apply (integrable_norm_rpow_iff hV.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hn₀.le]
    apply hVn.congr
    filter_upwards [hV₀] with ω hw
    rw [Real.norm_of_nonneg hw]
  have hWM : MemLp W (ENNReal.ofReal q) μ := by
    have hm : Measurable W := (continuous_abs.measurable.comp hX).pow_const _
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hnq.symm.nonneg]
    simpa only [Real.norm_of_nonneg (hW₀ _),hW] using hXn
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hnq hV₀ (ae_of_all _ hW₀) hVM hWM
  simp_rw [mul_comm (V _) (W _),hW,hq] at h
  exact h

/-- The nonnegative factor-weighted Cauchy–Schwarz bound used for the
two variance-amplitude terms of the Gaussian score estimates. -/
theorem sq_integral_mul_factor_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u V : Ω → ℝ} (hu : Measurable u) (hV : Measurable V) (hPos : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hVi : Integrable V μ) (hUi : Integrable (fun ω => (u ω)^2*V ω) μ) :
    (∫ ω, u ω*V ω ∂μ)^2 ≤ (∫ ω, V ω ∂μ)*(∫ ω, (u ω)^2*V ω ∂μ) := by
  let A := fun ω => u ω*Real.sqrt (V ω)
  let B := fun ω => Real.sqrt (V ω)
  have hA : Measurable A := hu.mul (Real.continuous_sqrt.measurable.comp hV)
  have hB : Measurable B := Real.continuous_sqrt.measurable.comp hV
  have hAsq : (fun ω => (A ω)^2) =ᵐ[μ] fun ω => (u ω)^2*V ω := by
    filter_upwards [hPos] with ω hw
    simp only [A,mul_pow,Real.sq_sqrt hw]
  have hBsq : (fun ω => (B ω)^2) =ᵐ[μ] V := by
    filter_upwards [hPos] with ω hw
    exact Real.sq_sqrt hw
  have hAlp : MemLp A 2 μ := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).2 (hUi.congr hAsq.symm)
  have hBlp : MemLp B 2 μ := (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).2 (hVi.congr hBsq.symm)
  have hconj : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq hconj
    (by simpa only [ENNReal.ofReal_ofNat] using hAlp) (by simpa only [ENNReal.ofReal_ofNat] using hBlp)
  have hAB : (fun ω => u ω*V ω) =ᵐ[μ] fun ω => A ω*B ω := by
    filter_upwards [hPos] with ω hw
    dsimp only [A,B]
    rw [mul_assoc, ← sq,Real.sq_sqrt hw]
  have hNorm : |∫ ω, u ω*V ω ∂μ| ≤ Real.sqrt (∫ ω, (u ω)^2*V ω ∂μ)*Real.sqrt (∫ ω, V ω ∂μ) := by
    rw [integral_congr_ae hAB]
    refine (norm_integral_le_integral_norm (fun ω => A ω*B ω)).trans ?_
    simpa only [norm_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow,
      integral_congr_ae hAsq,integral_congr_ae hBsq] using h
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hNorm 2
  rw [sq_abs,mul_pow,Real.sq_sqrt,Real.sq_sqrt] at hSq
  · simpa only [mul_comm] using hSq
  · exact integral_nonneg_of_ae hPos
  · exact integral_nonneg_of_ae (hPos.mono fun ω hw => mul_nonneg (sq_nonneg _) hw)

/-- An absolutely continuous curve of stopped stochastic-integral
moments satisfies the ( (2n-1)M_n) bound when its expected Itô
balance is dominated by the standard even-moment source. -/
theorem stochastic_score_even_moment_of_expected_ito
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X V : ℝ → Ω → ℝ) (g : ℝ → ℝ) {a b n M : ℝ}
    (hab : a ≤ b) (hn : 1 < n) (hM : 0 ≤ M)
    (hX : ∀ t, Measurable (X t)) (hV : ∀ t, Measurable (V t))
    (hXV : ∀ t ∈ Icc a b, Integrable (fun ω => |X t ω|^(2*n)) μ ∧
      Integrable (fun ω => (V t ω)^n) μ ∧ ∀ᵐ ω ∂μ, 0 ≤ V t ω)
    (hG : IntervalIntegrable g volume a b)
    (hg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ g t)
    (hVn : ∀ t ∈ Icc a b, (∫ ω, (V t ω)^n ∂μ)^(1/n) ≤ M)
    (hStart : ∀ᵐ ω ∂μ, X a ω = 0)
    (hAC : AbsolutelyContinuousOnInterval (fun t => ∫ ω, |X t ω|^(2*n) ∂μ) a b)
    (hIto : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun u => ∫ ω, |X u ω|^(2*n) ∂μ) t ≤
        n*(2*n-1)*g t*(∫ ω, |X t ω|^(2*n-2)*V t ω ∂μ)) :
    (∫ ω, |X b ω|^(2*n) ∂μ)^(1/n) ≤ (2*n-1)*M*(∫ t in a..b, g t) := by
  let f := fun t => ∫ ω, |X t ω|^(2*n) ∂μ
  have hn₀ := zero_lt_one.trans hn
  have hC : 0 ≤ (2*n-1)*M := mul_nonneg (by linarith only [hn]) hM
  have hf₀ : f a = 0 := by
    change (∫ ω, |X a ω|^(2*n) ∂μ) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [hStart] with ω hw
    rw [hw,abs_zero,Real.zero_rpow (by positivity : 2*n ≠ 0)]
    rfl
  have hF (t : ℝ) (_ : t ∈ Icc a b) : 0 ≤ f t :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hD : ∀ᵐ t ∂volume.restrict (Icc a b), deriv f t ≤
      n*((2*n-1)*M)*g t*(f t)^(1-1/n) := by
    filter_upwards [hIto,hg,ae_restrict_mem measurableSet_Icc] with t ht hgt htm
    obtain ⟨hXt,hVt,hV₀⟩ := hXV t htm
    have hHolder := integral_rpow_mul_le_even_moment μ (hX t) (hV t) hn hV₀ hXt hVt
    have hF₀ : 0 ≤ (f t)^(1-1/n) := Real.rpow_nonneg (hF t htm) _
    have hBound : (∫ ω, |X t ω|^(2*n-2)*V t ω ∂μ) ≤ M*(f t)^(1-1/n) :=
      hHolder.trans (mul_le_mul_of_nonneg_right (hVn t htm) hF₀)
    calc
      _ ≤ n*(2*n-1)*g t*(∫ ω, |X t ω|^(2*n-2)*V t ω ∂μ) := ht
      _ ≤ n*(2*n-1)*g t*(M*(f t)^(1-1/n)) :=
        mul_le_mul_of_nonneg_left hBound (mul_nonneg (mul_nonneg hn₀.le (by linarith only [hn])) hgt)
      _ = _ := by ring
  exact DufetelleMath.Analysis.rpow_inv_le_integral_of_deriv_le hab hn.le hC hAC hf₀ hF hG hg hD

/-- The three score budgets in Theorem 23.1 in terms of the second and
fourth directional time integrals. The supplied quotient estimates
are the Hölder and weighted variance bounds on the stopped integrals. -/
theorem stochastic_score_published_budgets
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A H U Z Q : Ω → ℝ} (hA : Measurable A) (hU : Measurable U) (hZ : Measurable Z) (hQ : Measurable Q)
    {c b ρ Δ m D N R₂ R₄ : ℝ} (hc : 0 < c) (hb : 0 < b) (hΔ : 0 < Δ)
    (hD : 0 ≤ D) (hR₄ : 0 ≤ R₄)
    (hH : ∀ᵐ ω ∂μ, 0 < H ω ∧ b*H ω ≤ A ω)
    (hIU : Integrable (fun ω => (U ω)^2/H ω) μ)
    (hIZ : Integrable (fun ω => (Z ω)^2/H ω) μ)
    (hIV : Integrable (fun ω => (U ω)^2/(H ω)^2) μ)
    (hIQ : Integrable (fun ω => (Q ω)^2/H ω) μ)
    (hDU : (∫ ω, (U ω)^2/H ω ∂μ) ≤ m*R₂)
    (hDZ : (∫ ω, (Z ω)^2/H ω ∂μ) ≤ D*R₂/(b*Δ))
    (hDV : (∫ ω, (U ω)^2/(H ω)^2 ∂μ) ≤ N*R₂/Δ)
    (hDQ : (∫ ω, (Q ω)^2/H ω ∂μ) ≤ D*R₄/(b^3*Δ)) :
    let α := fun ω => (-U ω+ρ*Z ω)/(2*Real.sqrt (c*A ω))
    let β := fun ω => U ω/(2*A ω)
    let γ := fun ω => -ρ*Q ω/(4*Real.sqrt (c*A ω))
    Integrable (fun ω => (α ω)^2) μ ∧ Integrable (fun ω => (β ω)^2) μ ∧
    Integrable (fun ω => |γ ω|) μ ∧
    (∫ ω, (α ω)^2 ∂μ) ≤ (m/(2*c*b)+ρ^2*D/(2*c*b^2*Δ))*R₂ ∧
    (∫ ω, (β ω)^2 ∂μ) ≤ (N/(4*b^2*Δ))*R₂ ∧
    (∫ ω, |γ ω| ∂μ) ≤ |ρ| *Real.sqrt (D*(R₄/Δ))/(4*Real.sqrt c*b^2) := by
  obtain ⟨hα,hβ,hαBound,hβBound⟩ :=
    conditionalGaussian_location_scale_second_moments μ hA hU hZ hc hb hH hIU hIZ hIV hDU hDZ hDV
  obtain ⟨hγ,hγBound⟩ :=
    conditionalGaussian_curvature_first_moment μ hA hQ hc hb hH hIQ hDQ
  refine ⟨hα,hβ,hγ,hαBound.trans_eq ?_,hβBound.trans_eq ?_,hγBound.trans_eq ?_⟩
  · field_simp [hc.ne',hb.ne',hΔ.ne']
  · field_simp [hb.ne',hΔ.ne']
  · have hN : 0 ≤ D*(R₄/Δ) := mul_nonneg hD (div_nonneg hR₄ hΔ.le)
    rw [show D*R₄/(b^3*Δ) = (D*(R₄/Δ))/b^3 by ring,
      Real.sqrt_div hN,show b^3 = b^2*b by ring,Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq hb.le, Real.sqrt_mul hc.le]
    have hS := Real.sq_sqrt hb.le
    have hc' := (Real.sqrt_pos.mpr hc).ne'
    have hb' := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hb.ne',hb',hc']
    ring_nf
    rw [hS]

end DufetelleMath.MathematicalFinance
