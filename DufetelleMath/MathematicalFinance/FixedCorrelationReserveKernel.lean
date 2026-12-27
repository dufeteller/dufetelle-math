/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSpotOccupationPotential
import Foundations.Probability.PaleyZygmund
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! The Gaussian reserve kernel and its fixed-correlation lower bound. -/

open MeasureTheory ProbabilityTheory Set
open DufetelleMath.Probability
open scoped NNReal ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- On the reserved Gaussian window, shifting the log-price before
taking the put expectation gives the exact Gaussian strike kernel for
the operator ∂zz - ∂z. -/
theorem fixedCorrelation_gaussian_smoothed_put_generator
    (m k d : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let f := fun z : ℝ =>
      d * ∫ y, max (1-Real.exp (y+z-k)) 0 * gaussianPDFReal m v y
    ∀ z, deriv (deriv f) z-deriv f z = d*gaussianPDFReal m v (k-z) := by
  intro f z
  let p := gaussianPDFReal m v
  let q := fun y => Real.exp y*p y
  have hP : Continuous p := by
    rw [show p = gaussianPDFReal m v from rfl,gaussianPDFReal_def]
    fun_prop
  have iP : Integrable p volume := integrable_gaussianPDFReal _ _
  have hQ : Continuous q := Real.continuous_exp.mul hP
  have iQ : Integrable q volume := by
    have h := integrable_exp_mul_gaussianReal (μ := m) (v := v) 1
    rw [gaussianReal_of_var_ne_zero _ hv] at h
    have hM : Measurable (gaussianPDF m v) := measurable_gaussianPDF _ _
    have hTop : ∀ᵐ x ∂volume, gaussianPDF m v x < ∞ :=
      ae_of_all _ fun x => by simp [gaussianPDF_def]
    have h' := (integrable_withDensity_iff_integrable_smul' hM hTop).1 h
    simpa [q,p,gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      smul_eq_mul,mul_comm] using h'
  let A := fun z : ℝ => ∫ y in Iic (k-z), p y
  let B := fun z : ℝ => ∫ y in Iic (k-z), q y
  have hA (y : ℝ) : HasDerivAt A (-p (k-y)) y := by
    convert (hasDerivAt_integral_Iic_of_continuous_integrable p hP iP (k-y)).comp y
      ((hasDerivAt_id y).const_sub k) using 1
    all_goals first | rfl | ring
  have hB (y : ℝ) : HasDerivAt B (-q (k-y)) y := by
    convert (hasDerivAt_integral_Iic_of_continuous_integrable q hQ iQ (k-y)).comp y
      ((hasDerivAt_id y).const_sub k) using 1
    all_goals first | rfl | ring
  have hForm : f = fun z => d*(A z-Real.exp (z-k)*B z) := by
    funext z
    change d * (∫ y, max (1-Real.exp (y+z-k)) 0*p y) = _
    congr 1
    have he : (fun y => max (1-Real.exp (y+z-k)) 0*p y) =
        (Iic (k-z)).indicator (fun y => p y-Real.exp (z-k)*q y) := by
      funext y
      by_cases hy : y ∈ Iic (k-z)
      · have hle : Real.exp (y+z-k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show y ≤ k-z from hy])
        rw [indicator_of_mem hy,max_eq_left (sub_nonneg.mpr hle)]
        dsimp only [q]
        rw [show y+z-k = z-k+y by ring,Real.exp_add]
        ring
      · have hle : 1 ≤ Real.exp (y+z-k) := Real.one_le_exp_iff.mpr (by linarith [not_le.mp (show ¬y ≤ k-z from hy)])
        rw [indicator_of_notMem hy,max_eq_right (sub_nonpos.mpr hle),zero_mul]
    rw [he,integral_indicator measurableSet_Iic,
      integral_sub iP.integrableOn (iQ.const_mul (Real.exp (z-k))).integrableOn,integral_const_mul]
  have hExp (y : ℝ) : HasDerivAt (fun z => Real.exp (z-k)) (Real.exp (y-k)) y := by
    simpa using ((hasDerivAt_id y).sub_const k).exp
  have hCancel (x : ℝ) : Real.exp (x-k)*q (k-x) = p (k-x) := by
    dsimp only [q]
    rw [← mul_assoc,← Real.exp_add,show x-k+(k-x) = 0 by ring,Real.exp_zero,one_mul]
  have hD₁ (x : ℝ) : HasDerivAt f (d*(-Real.exp (x-k)*B x)) x := by
    rw [hForm]
    convert ((HasDerivAt.fun_sub (hA x) (HasDerivAt.fun_mul (hExp x) (hB x)))).const_mul d using 1
    linear_combination -d*(hCancel x)
  have hD₁E : deriv f = fun x => d*(-Real.exp (x-k)*B x) := funext fun x => (hD₁ x).deriv
  have hNeg : HasDerivAt (fun x => -Real.exp (x-k)) (-Real.exp (z-k)) z := (hExp z).fun_neg
  have hD₂ := ((hNeg.fun_mul (hB z)).const_mul d).deriv
  rw [hD₁E,hD₂]
  linear_combination d*hCancel z

/-- The intersection retaining a lower moment event and excluding three
tail events has at least half of the original probability lower bound. -/
theorem measureReal_reserve_good_event_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E B₁ B₂ B₃ : Set Ω) {p : ℝ} (hE : p ≤ μ.real E)
    (h₁ : μ.real B₁ ≤ p/6) (h₂ : μ.real B₂ ≤ p/6) (h₃ : μ.real B₃ ≤ p/6) :
    p/2 ≤ μ.real (E \ (B₁ ∪ B₂ ∪ B₃)) := by
  have hBad : μ.real (B₁ ∪ B₂ ∪ B₃) ≤ p/2 := by
    have h := (measureReal_union_le (μ := μ) (B₁ ∪ B₂) B₃).trans
      (add_le_add (measureReal_union_le B₁ B₂) le_rfl)
    linarith only [h,h₁,h₂,h₃]
  linarith only [le_measureReal_sdiff (μ := μ) (s₁ := E) (s₂ := B₁ ∪ B₂ ∪ B₃),hE,hBad]

/-- On the event where the variance is bounded above and below, the
mean is bounded, and the time occupation is uniformly positive, the
integrated Gaussian reserve kernel has a quantitative positive bound. -/
theorem fixedCorrelation_gaussian_reserve_integral_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I m : Ω → ℝ) (A : Ω → ℝ≥0) (z : ℝ)
    {a₀ a₁ U q p d : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hq : 0 ≤ q) (hd : 0 ≤ d)
    (E : Set Ω) (hE : MeasurableSet E) (hP : p ≤ μ.real E)
    (hI : ∀ᵐ w ∂μ, 0 ≤ I w)
    (hGood : ∀ w ∈ E, q ≤ I w ∧ a₀ ≤ (A w:ℝ) ∧ (A w:ℝ) ≤ a₁ ∧ |m w| ≤ U)
    (hInt : Integrable (fun w => d*gaussianPDFReal (m w) (A w) z*I w) μ) :
    (p*q*d / Real.sqrt (2*Real.pi*a₁))*
        Real.exp (-((|z|+U)^2)/(2*a₀)) ≤
      ∫ w, d*gaussianPDFReal (m w) (A w) z*I w ∂μ := by
  let c := (Real.sqrt (2*Real.pi*a₁))⁻¹*Real.exp (-((|z|+U)^2)/(2*a₀))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hK (w : Ω) (hw : w ∈ E) : c ≤ gaussianPDFReal (m w) (A w) z := by
    obtain ⟨_,hL,hA,hM⟩ := hGood w hw
    have hv : 0 < (A w:ℝ) := ha₀.trans_le hL
    have hInv : (Real.sqrt (2*Real.pi*a₁))⁻¹ ≤ (Real.sqrt (2*Real.pi*(A w:ℝ)))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 (Real.sqrt_le_sqrt (by gcongr))
    have hDiff : |z-m w| ≤ |z|+U := (abs_sub _ _).trans (add_le_add le_rfl hM)
    have hSq : (z-m w)^2 ≤ (|z|+U)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDiff 2
    have hFrac : (z-m w)^2/(2*(A w:ℝ)) ≤ (|z|+U)^2/(2*a₀) :=
      div_le_div₀ (sq_nonneg _) hSq (by positivity) (by gcongr)
    have hExp := Real.exp_le_exp.mpr (neg_le_neg hFrac)
    change c ≤ (Real.sqrt (2*Real.pi*(A w:ℝ)))⁻¹*Real.exp (-((z-m w)^2)/(2*(A w:ℝ)))
    exact mul_le_mul hInv (by simpa only [neg_div] using hExp) (Real.exp_nonneg _) (by positivity)
  have hFn : ∀ᵐ w ∂μ, 0 ≤ d*gaussianPDFReal (m w) (A w) z*I w := by
    filter_upwards [hI] with w hw
    exact mul_nonneg (mul_nonneg hd (gaussianPDFReal_nonneg _ _ _)) hw
  have hPoint (w : Ω) (hw : w ∈ E) : d*c*q ≤ d*gaussianPDFReal (m w) (A w) z*I w :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hK w hw) hd) (hGood w hw).1 hq
      (mul_nonneg hd (gaussianPDFReal_nonneg _ _ _))
  calc
    _ = (d*c*q)*p := by dsimp only [c]; ring
    _ ≤ (d*c*q)*μ.real E := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ∫ w in E, d*c*q ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ w in E, d*gaussianPDFReal (m w) (A w) z*I w ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hInt.integrableOn hE hPoint
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self hFn hInt

/-- The explicit positive reserve term at fixed correlation. Only the
first and second moments of normalized occupation, the first moment
and inverse moment of the reserve, and the first absolute moment of
its centre enter the truncation. -/
theorem fixedCorrelation_truncated_reserve_positive
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X u : Ω → ℝ) (A : Ω → ℝ≥0) (z : ℝ)
    (hX : Measurable X) (hX₀ : ∀ w, 0 ≤ X w) (hX₂ : MemLp X 2 μ)
    (hU : Measurable u) (hA : Measurable A) (hA₀ : ∀ w, 0 < A w)
    (hAI : Integrable (fun w => (A w:ℝ)) μ) (hInvI : Integrable (fun w => (A w:ℝ)⁻¹) μ)
    (hUI : Integrable (fun w => |u w|) μ)
    {m M aMean aInvMean uMean d : ℝ}
    (hm : 0 < m) (hM : 0 < M) (haMean : 0 < aMean) (haInvMean : 0 < aInvMean)
    (huMean : 0 < uMean) (hd : 0 < d)
    (hXm : m ≤ ∫ w, X w ∂μ) (hXM : (∫ w, (X w)^2 ∂μ) ≤ M)
    (hAB : (∫ w, (A w:ℝ) ∂μ) ≤ aMean) (hInvB : (∫ w, (A w:ℝ)⁻¹ ∂μ) ≤ aInvMean)
    (hUB : (∫ w, |u w| ∂μ) ≤ uMean)
    (hInt : Integrable (fun w => d*gaussianPDFReal (u w) (A w) z*X w) μ) :
    let p := m^2/(4*M)
    let Ahi := 6*aMean/p
    let Alo := p/(6*aInvMean)
    let U := 6*uMean/p
    let C := (m*p*d/(4*Real.sqrt (2*Real.pi*Ahi)))*
      Real.exp (-((|z|+U)^2)/(2*Alo))
    0 < C ∧ C ≤ ∫ w, d*gaussianPDFReal (u w) (A w) z*X w ∂μ := by
  intro p Ahi Alo U C
  have hp : 0 < p := by dsimp only [p]; positivity
  have hHi : 0 < Ahi := by dsimp only [Ahi]; positivity
  have hLo : 0 < Alo := by dsimp only [Alo]; positivity
  have hUa : 0 < U := by dsimp only [U]; positivity
  let E := {w | m/2 ≤ X w}
  let B₁ := {w | Ahi ≤ (A w:ℝ)}
  let B₂ := {w | Alo⁻¹ ≤ (A w:ℝ)⁻¹}
  let B₃ := {w | U ≤ |u w|}
  let G := E \ (B₁ ∪ B₂ ∪ B₃)
  have hE : p ≤ μ.real E := measureReal_half_mean_lower_bound_of_second_moment
    μ X hX hX₀ hX₂ hm hM hXm hXM
  have hB₁ : μ.real B₁ ≤ p/6 := by
    have hM := (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun w => NNReal.coe_nonneg (A w)) hAI Ahi).trans hAB
    calc
      _ ≤ aMean/Ahi := (le_div_iff₀ hHi).2 (by simpa only [B₁,mul_comm] using hM)
      _ = p/6 := by
        dsimp only [Ahi]
        field_simp [haMean.ne',hp.ne']
  have hB₂ : μ.real B₂ ≤ p/6 := by
    have hM := (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun w => inv_nonneg.mpr (NNReal.coe_nonneg (A w))) hInvI Alo⁻¹).trans hInvB
    calc
      _ ≤ aInvMean/Alo⁻¹ := (le_div_iff₀ (inv_pos.mpr hLo)).2 (by simpa only [B₂,mul_comm] using hM)
      _ = p/6 := by
        dsimp only [Alo]
        field_simp [haInvMean.ne',hp.ne']
  have hB₃ : μ.real B₃ ≤ p/6 := by
    have hM := (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun w => abs_nonneg (u w)) hUI U).trans hUB
    calc
      _ ≤ uMean/U := (le_div_iff₀ hUa).2 (by simpa only [B₃,mul_comm] using hM)
      _ = p/6 := by
        dsimp only [U]
        field_simp [huMean.ne',hp.ne']
  have hPR : p/2 ≤ μ.real G :=
    measureReal_reserve_good_event_lower μ E B₁ B₂ B₃ hE hB₁ hB₂ hB₃
  have hG : MeasurableSet G :=
    (measurableSet_le measurable_const hX).diff
      (((measurableSet_le measurable_const hA.coe_nnreal_real).union
        (measurableSet_le measurable_const hA.coe_nnreal_real.inv)).union
        (measurableSet_le measurable_const (continuous_abs.measurable.comp hU)))
  have hGood (w : Ω) (hw : w ∈ G) : m/2 ≤ X w ∧ Alo ≤ (A w:ℝ) ∧
      (A w:ℝ) ≤ Ahi ∧ |u w| ≤ U := by
    have hn₁ : w ∉ B₁ := fun h => hw.2 (Or.inl (Or.inl h))
    have hn₂ : w ∉ B₂ := fun h => hw.2 (Or.inl (Or.inr h))
    have hn₃ : w ∉ B₃ := fun h => hw.2 (Or.inr h)
    have hMid : Alo ≤ (A w:ℝ) := ((inv_le_inv₀ (NNReal.coe_pos.mpr (hA₀ w)) hLo).1
      ((not_le.mp (show ¬Alo⁻¹ ≤ (A w:ℝ)⁻¹ from hn₂)).le))
    exact ⟨hw.1,hMid,(not_le.mp (show ¬Ahi ≤ (A w:ℝ) from hn₁)).le,
      (not_le.mp (show ¬U ≤ |u w| from hn₃)).le⟩
  have hLower := fixedCorrelation_gaussian_reserve_integral_lower μ X u A z hLo hHi
    (show 0 ≤ m/2 by positivity) hd.le G hG hPR (ae_of_all _ hX₀) hGood hInt
  refine ⟨by dsimp only [C]; positivity,?_⟩
  refine le_trans ?_ hLower
  apply le_of_eq
  dsimp only [C]
  ring

end DufetelleMath.MathematicalFinance
