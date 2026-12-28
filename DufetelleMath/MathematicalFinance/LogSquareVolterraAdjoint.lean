/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BackwardVolterraOperator
import DufetelleMath.MathematicalFinance.LogSquareVolterraPrice

/-! The backward adjoint of the log-square Volterra Jacobian. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

namespace LogSquareVolterraData

variable (d : LogSquareVolterraData)

private theorem timeLinf_integrable_mul (u v : TimeLinf d.T) :
    Integrable (fun t => u t * v t) d.timeMeasure :=
  ((Lp.memLp u).mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)).integrable_mul
    ((Lp.memLp v).mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top))

private theorem memLp_top_of_adjoint_balance
    {b : ℝ → ℝ} (hb : Measurable b)
    (hBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (l : TimeLinf d.T) {v : ℝ → ℝ} (hv : MemLp v 2 d.timeMeasure)
    (hEq : ∀ᵐ t ∂d.timeMeasure,
      d.rateFactor b t * v t + (∫ r in t..d.T, b r * d.linearKernel b t r * v r) = l t) :
    MemLp v ∞ d.timeMeasure := by
  let ν := d.timeMeasure
  let C := d.bUpper * d.kernelLipschitz
  let M := ∫ r, |v r| ∂ν
  have hC : 0 ≤ C := mul_nonneg d.bUpper_pos.le d.kernelLipschitz_nonneg
  have hvI : Integrable v ν := hv.integrable one_le_two
  refine memLp_top_of_bound hv.aestronglyMeasurable ((‖l‖ + C*M)/d.mLower) ?_
  filter_upwards [hEq, ae_norm_le_norm_LpTop ν l, ae_restrict_mem measurableSet_Ioc] with t he hl ht
  let K := fun r => b r * d.linearKernel b t r
  let μt := volume.restrict (Ioc t d.T)
  have hSub : μt ≤ ν := Measure.restrict_mono (Ioc_subset_Ioc_left ht.1.le) le_rfl
  have hKt (r : ℝ) (hr : r ∈ Ioc t d.T) : |K r| ≤ C := by
    have hu := hBand r ⟨ht.1.le.trans hr.1.le,hr.2⟩
    have hK := d.linearKernel_mem ht.1.le hr.1.le hr.2 (hBand t ⟨ht.1.le,ht.2⟩).1
    change |b r * d.linearKernel b t r| ≤ C
    rw [abs_mul, abs_of_nonneg (d.bLower_pos.le.trans hu.1), abs_of_nonneg hK.1]
    exact mul_le_mul hu.2 hK.2 hK.1 d.bUpper_pos.le
  have hM : Measurable K :=
    hb.mul ((d.measurable_drift.comp (measurable_const.prodMk measurable_id)).add
      ((d.measurable_leverage.comp (measurable_const.prodMk measurable_id)).div measurable_const))
  have hKb : ∀ᵐ r ∂μt, |K r * v r| ≤ C * |v r| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hKt r hr) (abs_nonneg _)
  have hIv : Integrable v μt := hvI.mono_measure hSub
  have hI : Integrable (fun r => K r * v r) μt :=
    (hIv.abs.const_mul C).mono' (hM.aestronglyMeasurable.mul hIv.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hKb)
  have hBound : |∫ r in t..d.T, K r * v r| ≤ C*M := by
    rw [intervalIntegral.integral_of_le ht.2]
    calc
      _ ≤ ∫ r, |K r * v r| ∂μt := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μt) (fun r => K r * v r)
      _ ≤ ∫ r, C * |v r| ∂μt := integral_mono_ae hI.abs (hIv.abs.const_mul _) hKb
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono_measure hSub (ae_of_all _ fun _ => abs_nonneg _) hvI.abs) hC
  have htF := (d.rateFactor_mem hb (fun s hs =>
    ⟨d.bLower_pos.le.trans (hBand s hs).1,(hBand s hs).2⟩) ⟨ht.1.le,ht.2⟩).1
  rw [Real.norm_eq_abs]
  apply (le_div_iff₀ d.mLower_pos).mpr
  rw [mul_comm |v t|]
  calc
    _ ≤ d.rateFactor b t * |v t| := mul_le_mul_of_nonneg_right htF (abs_nonneg _)
    _ = |d.rateFactor b t * v t| := by rw [abs_mul, abs_of_nonneg (d.mLower_pos.le.trans htF)]
    _ = |l t - (∫ r in t..d.T, K r * v r)| := by
      congr 1
      exact eq_sub_of_add_eq he
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hl) hBound)

/-- The normalized backward resolvent solves the adjoint equation and
transposes the actual Fréchet derivative in the integral pairing. -/
theorem exists_jacobianLp_backward_adjoint {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) (l : TimeLinf d.T) :
    ∃ adj : TimeLinf d.T,
      (∀ᵐ t ∂d.timeMeasure,
        d.rateFactor b₀ t * adj t + (∫ r in t..d.T, b₀ r * d.linearKernel b₀ t r * adj r) = l t) ∧
      (∀ h : TimeLinf d.T, (∫ t, d.jacobianLp b hb h t * adj t ∂d.timeMeasure) =
        ∫ t, h t * l t ∂d.timeMeasure) ∧
      (∀ v : ℝ → ℝ, MemLp v 2 d.timeMeasure →
        (∀ᵐ t ∂d.timeMeasure,
          d.rateFactor b₀ t * v t + (∫ r in t..d.T, b₀ r * d.linearKernel b₀ t r * v r) = l t) →
        v =ᵐ[d.timeMeasure] adj) := by
  let ν := d.timeMeasure
  obtain ⟨f, hf, he⟩ := d.exists_measurable_rateFactor_eq hb₀
  have hfLower (t : ℝ) (ht : t ∈ Icc 0 d.T) : d.mLower ≤ f t := by
    rw [he ht]
    exact (d.rateFactor_mem hb₀ (fun s hs =>
      ⟨d.bLower_pos.le.trans (hBand s hs).1,(hBand s hs).2⟩) ht).1
  let K := d.normalizedJacobianKernel b₀ f hb₀ hf hBand hfLower
  let A := K.operator d.T_nonneg
  let B := K.backwardOperator d.T_nonneg
  let F := d.rateFactorLp b
  let D := mulLpTop ν F
  have hF : (F : ℝ → ℝ) =ᵐ[ν] f := by
    filter_upwards [d.rateFactorLp_ae_eq hRep, ae_restrict_mem measurableSet_Ioc] with t ht htI
    exact ht.trans (he ⟨htI.1.le,htI.2⟩).symm
  have hF₀ : ∀ᵐ t ∂ν, d.mLower ≤ F t := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioc] with t ht htI
    rw [ht]
    exact hfLower t ⟨htI.1.le,htI.2⟩
  let E := mulLpTop ν (positiveInvLpTop ν F d.mLower_pos hF₀)
  obtain ⟨hDE,hED⟩ := mulLpTop_positiveInv_inverse ν F d.mLower_pos hF₀
  obtain ⟨S,hLeft,hRight⟩ := K.exists_backward_resolvent d.T_nonneg
  let X := S l
  let adj := E X
  have hX : X + B X = l := by
    have hh := congrArg (fun L : TimeLinf d.T →L[ℝ] TimeLinf d.T => L l) hLeft
    change ((1+B)*S) l = (1 : TimeLinf d.T →L[ℝ] TimeLinf d.T) l at hh
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, X] using hh
  have hDX : D adj = X := congrArg (fun L : TimeLinf d.T →L[ℝ] TimeLinf d.T => L X) hDE
  have hDXae : (X : ℝ → ℝ) =ᵐ[ν] fun t => f t * adj t := by
    filter_upwards [mulLpTop_ae ν F adj,hF] with t ht hFt
    change D adj t = _ at ht
    rw [hDX,hFt] at ht
    exact ht
  have hFactor : d.jacobianLp b hb = D*(1+A) :=
    d.jacobianLp_eq_normalized hb hRep hb₀ hf hBand hfLower he
  have hBackward (u : TimeLinf d.T) :
      ((D u + B (D u) : TimeLinf d.T) : ℝ → ℝ) =ᵐ[ν] fun t =>
        d.rateFactor b₀ t * u t + (∫ r in t..d.T, b₀ r * d.linearKernel b₀ t r * u r) := by
    have hDu : (D u : ℝ → ℝ) =ᵐ[ν] fun t => f t * u t := by
      filter_upwards [mulLpTop_ae ν F u, hF] with t ht htF
      change D u t = _ at ht
      rw [ht,htF]
    have hSuffix {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
        (∫ r in t..d.T, K.kernel (t,r) * D u r) =
          ∫ r in t..d.T, b₀ r * d.linearKernel b₀ t r * u r := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
      apply integral_congr_ae
      have hμ : volume.restrict (Ioc t d.T) ≤ ν :=
        Measure.restrict_mono (Ioc_subset_Ioc_left ht.1.le) le_rfl
      filter_upwards [hDu.filter_mono (ae_mono hμ), ae_restrict_mem measurableSet_Ioc]
        with r hXr hr
      have hfr := (d.mLower_pos.trans_le (hfLower r ⟨(ht.1.trans hr.1).le,hr.2⟩)).ne'
      change ((b₀ r/f r) * d.linearKernel b₀ t r) * D u r = _
      rw [hXr]
      field_simp [hfr]
    filter_upwards [Lp.coeFn_add (D u) (B (D u)), hDu, K.backwardOperator_ae_eq d.T_nonneg (D u),
      ae_restrict_mem measurableSet_Ioc] with t hSum hXt htB ht
    rw [hSum,Pi.add_apply, hXt, show B (D u) t = ∫ r in t..d.T, K.kernel (t,r) * D u r from htB,
      hSuffix ht, he ⟨ht.1.le,ht.2⟩]
  refine ⟨adj, ?_, ?_, ?_⟩
  · have hAdj : D adj + B (D adj) = l := by rw [hDX,hX]
    have hh := (hBackward adj).symm
    rw [hAdj] at hh
    filter_upwards [hh] with t ht
    exact ht
  · intro h
    have hJ : (∫ t, d.jacobianLp b hb h t * adj t ∂ν) =
        ∫ t, (h t + A h t) * X t ∂ν := by
      rw [hFactor]
      apply integral_congr_ae
      filter_upwards [mulLpTop_ae ν F (h+A h), Lp.coeFn_add h (A h),
        mulLpTop_ae ν F adj] with t ht htA htD
      change D (h+A h) t * adj t = _
      rw [show D (h+A h) t = F t * (h+A h) t from ht, htA, Pi.add_apply]
      change D adj t = F t * adj t at htD
      rw [hDX] at htD
      rw [htD]
      ring
    have hTrans := K.integral_operator_mul_eq_backward d.T_nonneg h X
    change (∫ t, A h t * X t ∂ν) = ∫ t, h t * B X t ∂ν at hTrans
    rw [hJ]
    simp_rw [add_mul]
    rw [integral_add (f := fun t => h t * X t) (g := fun t => A h t * X t)
      (d.timeLinf_integrable_mul h X) (d.timeLinf_integrable_mul (A h) X), hTrans,
      ← integral_add (f := fun t => h t * X t) (g := fun t => h t * B X t)
        (d.timeLinf_integrable_mul h X) (d.timeLinf_integrable_mul h (B X))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add X (B X)] with t ht
    rw [hX, Pi.add_apply] at ht
    rw [ht,mul_add]

  · intro v hv hEq
    have hvTop := d.memLp_top_of_adjoint_balance hb₀ hBand l hv hEq
    let u := hvTop.toLp v
    have hu : (u : ℝ → ℝ) =ᵐ[ν] v := hvTop.coeFn_toLp
    have hU : D u + B (D u) = l := by
      apply Lp.ext
      filter_upwards [hBackward u,hEq,hu,ae_restrict_mem measurableSet_Ioc] with t ht heq hut htI
      rw [ht,hut,← heq]
      congr 1
      rw [intervalIntegral.integral_of_le htI.2, intervalIntegral.integral_of_le htI.2]
      apply integral_congr_ae
      filter_upwards [hu.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left htI.1.le) le_rfl))]
        with r hr
      rw [hr]
    have hDX' : D u = X := by
      have hh := congrArg (fun L : TimeLinf d.T →L[ℝ] TimeLinf d.T => L (D u)) hRight
      change (S*(1+B)) (D u) = (1 : TimeLinf d.T →L[ℝ] TimeLinf d.T) (D u) at hh
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self,
        hU, X] using hh.symm
    have hUeq : u = adj := by
      have hh : E (D u) = E (D adj) := congrArg E (hDX'.trans hDX.symm)
      rw [← show (E*D) u = E (D u) from rfl, ← show (E*D) adj = E (D adj) from rfl,
        hED, one_apply_eq_self, one_apply_eq_self] at hh
      exact hh
    simpa only [hUeq] using hu.symm

/-- The derivative of the portfolio price with respect to the observed
maturity rate is integration against the backward adjoint. The adjoint
source is the exact sum of the diagonal, the earlier-time price kernel
and the transposed future-time kernel. -/
theorem exists_calibratedMarkedPrice_adjoint (W : BoundedObservationKernel d.T)
    {b : TimeLinf d.T} (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    ∃ (calibrate : TimeLinf d.T → TimeLinf d.T) (adj : TimeLinf d.T),
      calibrate (d.marketRateLp b) = b ∧
      (∀ᶠ g in 𝓝 (d.marketRateLp b), d.marketRateLp (calibrate g) = g ∧
        ∀ᵐ t ∂d.timeMeasure, 0 < calibrate g t) ∧
      AnalyticAt ℝ (d.markedPriceLp W ∘ calibrate) (d.marketRateLp b) ∧
      HasStrictFDerivAt (d.markedPriceLp W ∘ calibrate)
        ((integralLpTop d.timeMeasure).comp (mulLpTop d.timeMeasure adj)) (d.marketRateLp b) ∧
      (∀ᵐ t ∂d.timeMeasure,
        d.rateFactor b₀ t * adj t + (∫ r in t..d.T, b₀ r * d.linearKernel b₀ t r * adj r) =
          W.weight (t,t) * d.m t +
          (∫ s in 0..t, W.weight (s,t) * (d.drift (s,t) * b₀ s + d.leverage (s,t) * Real.sqrt (b₀ s))) +
          (∫ r in t..d.T, W.weight (t,r) * b₀ r * d.linearKernel b₀ t r)) := by
  let l := d.markedPriceSourceLp W b b₀ hb₀ hBand
  obtain ⟨adj,hEq,hPair,_⟩ := d.exists_jacobianLp_backward_adjoint hb hRep hb₀ hBand l
  obtain ⟨calibrate,L,hCal,haCal,hdCal,_,hBal⟩ :=
    d.exists_analytic_marketRateLp_localInverse hb hRep hb₀ hBand
  have haPrice : AnalyticAt ℝ (d.markedPriceLp W) (calibrate (d.marketRateLp b)) :=
    hCal.symm ▸ d.analyticAt_markedPriceLp W b hb
  have hdPrice : HasStrictFDerivAt (d.markedPriceLp W) (d.markedPriceDerivativeLp W b hb)
      (calibrate (d.marketRateLp b)) :=
    hCal.symm ▸ d.hasStrictFDerivAt_markedPriceLp W b hb
  have hdRate : HasFDerivAt d.marketRateLp (d.jacobianLp b hb) (calibrate (d.marketRateLp b)) :=
    hCal.symm ▸ (d.analyticAnd_hasStrictFDerivAt_marketRateLp b hb).2.hasFDerivAt
  have hJLn : (d.jacobianLp b hb).comp L = ContinuousLinearMap.id ℝ (TimeLinf d.T) := by
    refine (hdRate.comp _ hdCal.hasFDerivAt).unique ?_
    exact (hasFDerivAt_id (d.marketRateLp b)).congr_of_eventuallyEq
      (hBal.mono fun _ h => h.1)
  refine ⟨calibrate, adj, hCal, hBal, haPrice.comp haCal, ?_, ?_⟩
  · refine (hdPrice.comp _ hdCal).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro h
    change d.markedPriceDerivativeLp W b hb (L h) = integralLpTop d.timeMeasure
      (mulLpTop d.timeMeasure adj h)
    rw [d.markedPriceDerivativeLp_eq_source_pairing W hb hRep hb₀ hBand, integralLpTop_apply]
    have hId : d.jacobianLp b hb (L h) = h :=
      congrArg (fun U : TimeLinf d.T →L[ℝ] TimeLinf d.T => U h) hJLn
    calc
      _ = ∫ t, L h t * l t ∂d.timeMeasure := integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
      _ = ∫ t, d.jacobianLp b hb (L h) t * adj t ∂d.timeMeasure := (hPair (L h)).symm
      _ = _ := by
        rw [hId]
        apply integral_congr_ae
        filter_upwards [mulLpTop_ae d.timeMeasure adj h] with t ht
        rw [ht, mul_comm]
  · filter_upwards [hEq, d.markedPriceSourceLp_ae_eq W hRep hb₀ hBand] with t he hl
    exact he.trans hl

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
