/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraAEData
import DufetelleMath.MathematicalFinance.OrderedSquarePriceKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Exact matching of the maturity price by the Volterra rate. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The diagonal and ordered parts of the log-square price up to maturity. -/
noncomputable def logSquareVolterraMaturityPrice (m : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ)
    (b : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∫ t in 0..u, b t * m t) +
    ∫ z in {z : ℝ × ℝ | z.1 < z.2}, b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1))
      ∂(volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))

/-- The almost-everywhere Volterra balance matches the absolutely
continuous market price at every maturity. Integrability of the
two-time kernel is needed only on the chronological triangle. -/
theorem eqOn_logSquareVolterraMaturityPrice_of_ae_balance {T : ℝ} (hT : 0 ≤ T)
    (m Q b : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ)
    (hQ : AbsolutelyContinuousOnInterval Q 0 T) (hQ₀ : Q 0 = 0)
    (hBalance : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      b t * logSquareVolterraRateFactor m B₂ C b t = deriv Q t)
    (hD : IntervalIntegrable (fun t => b t * m t) volume 0 T)
    (hK : IntegrableOn (fun z => b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1)))
      {z : ℝ × ℝ | z.1 < z.2} ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)))) :
    EqOn (logSquareVolterraMaturityPrice m B₂ C b) Q (Icc 0 T) := by
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let K := fun z : ℝ × ℝ => b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1))
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK' := hK.integrable_indicator hA
  obtain ⟨hPrimitive, _, _⟩ := maturityPrice_eq_primitive_and_ae_hasDerivAt hT
    (fun t => b t * m t) (A.indicator K) hD hK'
  intro u hu
  let ν := volume.restrict (Ioc 0 u)
  have hν : ν ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hu.2) le_rfl
  have hp : (∫ t in 0..u, b t * m t) + (∫ z in A, A.indicator K z ∂ν.prod ν) =
      ∫ t in 0..u, b t * m t + ∫ s in 0..t, A.indicator K (s,t) := hPrimitive hu
  have hTriangle : (∫ z in A, K z ∂ν.prod ν) = ∫ z in A, A.indicator K z ∂ν.prod ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA] with z hz
    exact (indicator_of_mem hz _).symm
  have hQ' : AbsolutelyContinuousOnInterval Q 0 u := hQ.mono (by
    rw [uIcc_of_le hu.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right hu.2)
  change (∫ t in 0..u, b t * m t) + ∫ z in A, K z ∂ν.prod ν = Q u
  have hQD : Q u = ∫ t in 0..u, deriv Q t := by
    rw [hQ'.integral_deriv_eq_sub, hQ₀, sub_zero]
  rw [hTriangle, hp, hQD]
  rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
  apply integral_congr_ae
  filter_upwards [hBalance.filter_mono (ae_mono hν), ae_restrict_mem measurableSet_Ioc] with t hBt ht
  have hInner : (∫ s in 0..t, A.indicator K (s,t)) = ∫ s in 0..t, K (s,t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
    intro s hs
    exact indicator_of_mem (show (s,t) ∈ A from hs.2) K
  rw [hInner, show (fun s => K (s,t)) = (fun s => b t * (B₂ (s,t) * b s + C (s,t) * Real.sqrt (b s))) from rfl,
    intervalIntegral.integral_const_mul, ← mul_add]
  exact hBt

/-- A positive bounded maturity-rate curve is reproduced at all
maturities by a positive bounded leverage. Another measurable
nonnegative solution of the same maturity-rate equation agrees almost
everywhere. -/
theorem exists_logSquareVolterra_maturity_calibration {T : ℝ} (hT : 0 ≤ T)
    (Q m : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ) (hm : Measurable m)
    (hB₂ : Measurable B₂) (hC : Measurable C)
    (hQ : AbsolutelyContinuousOnInterval Q 0 T) (hQ₀ : Q 0 = 0)
    {mLower mUpper gLower gUpper BUpper CUpper : ℝ}
    (hm₀ : 0 < mLower) (hg₀ : 0 < gLower) (hm₁ : mLower ≤ mUpper) (hg₁ : gLower ≤ gUpper)
    (hB₁ : 0 ≤ BUpper) (hC₁ : 0 ≤ CUpper)
    (hmBound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), m t ∈ Icc mLower mUpper)
    (hgBound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv Q t ∈ Icc gLower gUpper)
    (hKernel : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)),
      z.1 < z.2 → B₂ z ∈ Icc 0 BUpper ∧ C z ∈ Icc 0 CUpper) :
    let bUpper := gUpper / mLower
    let bLower := gLower / (mUpper + T * (BUpper * bUpper + CUpper * Real.sqrt bUpper))
    ∃ b : ℝ → ℝ, Measurable b ∧ (∀ t ∈ Icc 0 T, b t ∈ Icc bLower bUpper) ∧
      EqOn (logSquareVolterraMaturityPrice m B₂ C b) Q (Icc 0 T) ∧
      (∀ c : ℝ → ℝ, Measurable c →
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ c t) →
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), c t * logSquareVolterraRateFactor m B₂ C c t = deriv Q t) →
        c =ᵐ[volume.restrict (Ioc 0 T)] b) := by
  obtain ⟨b,hb,hBand,hBalance,hUnique⟩ :=
    exists_logSquareVolterra_leverage_ae hT m (deriv Q) B₂ C hm (measurable_deriv Q) hB₂ hC
      hm₀ hg₀ hm₁ hg₁ hB₁ hC₁ hmBound hgBound hKernel
  let bUpper := gUpper / mLower
  let bLower := gLower / (mUpper + T * (BUpper * bUpper + CUpper * Real.sqrt bUpper))
  have hb₁ : 0 < bUpper := div_pos (hg₀.trans_le hg₁) hm₀
  have hb₀ : 0 < bLower := div_pos hg₀ (add_pos_of_pos_of_nonneg (hm₀.trans_le hm₁)
    (mul_nonneg hT (add_nonneg (mul_nonneg hB₁ hb₁.le) (mul_nonneg hC₁ (Real.sqrt_nonneg _)))))
  let ν := volume.restrict (Ioc 0 T)
  have hD : IntervalIntegrable (fun t => b t * m t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.of_bound (hb.mul hm).aestronglyMeasurable (bUpper * mUpper) ?_
    filter_upwards [hmBound, ae_restrict_mem measurableSet_Ioc] with t hmt ht
    have hbt := hBand t ⟨ht.1.le,ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb₀.le.trans hbt.1) (hm₀.le.trans hmt.1))]
    exact mul_le_mul hbt.2 hmt.2 (hm₀.le.trans hmt.1) hb₁.le
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let K := fun z : ℝ × ℝ => b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1))
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK : IntegrableOn K A (ν.prod ν) := by
    have hf : Measurable K :=
      (hb.comp measurable_snd).mul ((hB₂.mul (hb.comp measurable_fst)).add
        (hC.mul (Real.continuous_sqrt.measurable.comp (hb.comp measurable_fst))))
    refine Integrable.of_bound hf.aestronglyMeasurable
      (bUpper * (BUpper * bUpper + CUpper * Real.sqrt bUpper)) ?_
    have hLeft : ∀ᵐ z ∂ν.prod ν, z.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hRight : ∀ᵐ z ∂ν.prod ν, z.2 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ae_restrict_of_ae hLeft, ae_restrict_of_ae hRight, ae_restrict_of_ae hKernel,
      ae_restrict_mem hA] with z hzs hzt hBC hz
    obtain ⟨hBz,hCz⟩ := hBC hz
    have hbs := hBand z.1 ⟨hzs.1.le,hzs.2⟩
    have hbt := hBand z.2 ⟨hzt.1.le,hzt.2⟩
    have hz₀ : 0 ≤ B₂ z * b z.1 + C z * Real.sqrt (b z.1) := add_nonneg
      (mul_nonneg hBz.1 (hb₀.le.trans hbs.1)) (mul_nonneg hCz.1 (Real.sqrt_nonneg _))
    change ‖b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1))‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb₀.le.trans hbt.1) hz₀)]
    exact mul_le_mul hbt.2
      (add_le_add (mul_le_mul hBz.2 hbs.2 (hb₀.le.trans hbs.1) hB₁)
        (mul_le_mul hCz.2 (Real.sqrt_le_sqrt hbs.2) (Real.sqrt_nonneg _) hC₁))
      hz₀ hb₁.le
  exact ⟨b,hb,hBand,
    eqOn_logSquareVolterraMaturityPrice_of_ae_balance hT m Q b B₂ C hQ hQ₀ hBalance hD hK,hUnique⟩

end DufetelleMath.MathematicalFinance
