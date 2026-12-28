/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BackwardVolterraOperator
import DufetelleMath.MathematicalFinance.LogSquareVolterraAnalytic
import DufetelleMath.MathematicalFinance.OrderedSquarePriceKernels

/-! The analytic price of a signed portfolio of marked squares. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Integration of an essentially bounded real field over a finite
measure, viewed as a continuous linear functional. -/
noncomputable def integralLpTop {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] :
    Lp ℝ ∞ μ →L[ℝ] ℝ :=
  let L : Lp ℝ ∞ μ →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => (integral_congr_ae (Lp.coeFn_add f g)).trans
      (integral_add ((Lp.memLp f).integrable (by simp)) ((Lp.memLp g).integrable (by simp)))
    map_smul' := fun c f => (integral_congr_ae (Lp.coeFn_smul c f)).trans (integral_smul c (f : Z → ℝ)) }
  L.mkContinuous (μ.real univ) fun f => by
    have hI : Integrable f μ := (Lp.memLp f).integrable (by simp)
    calc
      ‖L f‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, ‖f‖ ∂μ := integral_mono_ae hI.norm (integrable_const _) (ae_norm_le_norm_LpTop μ f)
      _ = _ := by rw [integral_const, smul_eq_mul]

theorem integralLpTop_apply {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (f : Lp ℝ ∞ μ) : integralLpTop μ f = ∫ x, f x ∂μ := rfl

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

/-- A signed observation kernel with a bound on the chronological
triangle including its diagonal. -/
structure BoundedObservationKernel (T : ℝ) where
  weight : ℝ × ℝ → ℝ
  measurable_weight : Measurable weight
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_weight_le (s t : ℝ) : 0 ≤ s → s ≤ t → t ≤ T → |weight (s,t)| ≤ bound

namespace LogSquareVolterraData

variable (d : LogSquareVolterraData) (W : BoundedObservationKernel d.T)

private theorem diagonalWeight_memLp : MemLp (fun t => W.weight (t,t) * d.m t) ∞ d.timeMeasure := by
  have hm : Measurable (fun t => W.weight (t,t) * d.m t) :=
    (W.measurable_weight.comp (measurable_id.prodMk measurable_id)).mul d.measurable_m
  refine memLp_top_of_bound hm.aestronglyMeasurable (W.bound * d.mUpper) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hmt := d.m_mem t ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.mLower_pos.le.trans hmt.1)]
  exact mul_le_mul (W.abs_weight_le t t ht.1.le le_rfl ht.2) hmt.2
    (d.mLower_pos.le.trans hmt.1) W.bound_nonneg

private noncomputable def diagonalWeightLp : TimeLinf d.T :=
  (d.diagonalWeight_memLp W).toLp _

/-- The observation weight times the drift price kernel. -/
def weightedDriftKernel : BoundedVolterraKernel d.T where
  kernel := fun z => W.weight z * d.drift z
  measurable_kernel := W.measurable_weight.mul d.measurable_drift
  bound := W.bound * d.driftUpper
  bound_nonneg := mul_nonneg W.bound_nonneg d.driftUpper_nonneg
  kernel_le s t hs hst ht := by
    have hB := d.drift_mem s t hs.le hst.le ht
    rw [abs_mul, abs_of_nonneg hB.1]
    exact mul_le_mul (W.abs_weight_le s t hs.le hst.le ht) hB.2 hB.1 W.bound_nonneg

/-- The observation weight times the crossed price kernel. -/
def weightedLeverageKernel : BoundedVolterraKernel d.T where
  kernel := fun z => W.weight z * d.leverage z
  measurable_kernel := W.measurable_weight.mul d.measurable_leverage
  bound := W.bound * d.leverageUpper
  bound_nonneg := mul_nonneg W.bound_nonneg d.leverageUpper_nonneg
  kernel_le s t hs hst ht := by
    have hC := d.leverage_mem s t hs.le hst.le ht
    rw [abs_mul, abs_of_nonneg hC.1]
    exact mul_le_mul (W.abs_weight_le s t hs.le hst.le ht) hC.2 hC.1 W.bound_nonneg

/-- The diagonal and ordered factor of the marked portfolio price. -/
noncomputable def markedFactorLp (b : TimeLinf d.T) : TimeLinf d.T :=
  d.diagonalWeightLp W + (d.weightedDriftKernel W).operator d.T_nonneg b +
    (d.weightedLeverageKernel W).operator d.T_nonneg (sqrtLpTop d.timeMeasure b)

/-- The price functional of a signed portfolio of marked squares. -/
noncomputable def markedPriceLp (b : TimeLinf d.T) : ℝ :=
  integralLpTop d.timeMeasure (mulLpTop d.timeMeasure b (d.markedFactorLp W b))

private theorem weightedAction_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[d.timeMeasure] g)
    {t : ℝ} (ht : t ∈ Ioc 0 d.T) (K : ℝ × ℝ → ℝ) :
    (∫ s in 0..t, W.weight (s,t) * K (s,t) * f s) =
      ∫ s in 0..t, W.weight (s,t) * K (s,t) * g s := by
  rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))]
    with s hst
  rw [hst]

/-- The marked factor in its ordinary interval-integral representation. -/
theorem markedFactorLp_ae_eq {b : TimeLinf d.T} {b₀ : ℝ → ℝ}
    (hb : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) :
    (d.markedFactorLp W b : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t =>
      W.weight (t,t) * d.m t + (∫ s in 0..t, W.weight (s,t) *
        (d.drift (s,t) * b₀ s + d.leverage (s,t) * Real.sqrt (b₀ s))) := by
  let c := sqrtLpTop d.timeMeasure b
  let A := (d.weightedDriftKernel W).operator d.T_nonneg b
  let B := (d.weightedLeverageKernel W).operator d.T_nonneg c
  have hc : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t => Real.sqrt (b₀ t) :=
    (sqrtLpTop_ae d.timeMeasure b).trans (hb.fun_comp Real.sqrt)
  filter_upwards [Lp.coeFn_add (d.diagonalWeightLp W + A) B,
    Lp.coeFn_add (d.diagonalWeightLp W) A, (d.diagonalWeight_memLp W).coeFn_toLp,
    (d.weightedDriftKernel W).operator_ae_eq_applyFun d.T_nonneg b,
    (d.weightedLeverageKernel W).operator_ae_eq_applyFun d.T_nonneg c,
    ae_restrict_mem measurableSet_Ioc] with t hSum hMA hM hA hB ht
  change (d.diagonalWeightLp W+A+B) t = _
  rw [hSum, Pi.add_apply, hMA, Pi.add_apply,
    show (d.diagonalWeightLp W) t = W.weight (t,t) * d.m t from hM,
    show A t = (d.weightedDriftKernel W).applyFun b t from hA,
    show B t = (d.weightedLeverageKernel W).applyFun c t from hB,
    (d.weightedDriftKernel W).applyFun_eq_intervalIntegral b ht,
    (d.weightedLeverageKernel W).applyFun_eq_intervalIntegral c ht]
  change W.weight (t,t) * d.m t + (∫ s in 0..t, W.weight (s,t) * d.drift (s,t) * b s) +
    (∫ s in 0..t, W.weight (s,t) * d.leverage (s,t) * c s) = _
  have hDInt : IntervalIntegrable (fun s => W.weight (s,t) * d.drift (s,t) * b₀ s) volume 0 t :=
    (d.weightedDriftKernel W).intervalIntegrable_slice hb ht
  have hCInt : IntervalIntegrable (fun s => W.weight (s,t) * d.leverage (s,t) * Real.sqrt (b₀ s))
      volume 0 t := (d.weightedLeverageKernel W).intervalIntegrable_slice hc ht
  rw [d.weightedAction_congr_ae W hb ht d.drift, d.weightedAction_congr_ae W hc ht d.leverage, add_assoc,
    ← intervalIntegral.integral_add hDInt hCInt]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  ring

/-- The bounded-class portfolio functional agrees exactly with the
diagonal and ordered market-kernel price for leverage represented in
its band. -/
theorem markedPriceLp_eq_ordered_kernels {b : TimeLinf d.T} {b₀ : ℝ → ℝ}
    (hb : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    d.markedPriceLp W b = (∫ t, W.weight (t,t) * b₀ t * d.m t ∂d.timeMeasure) +
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, W.weight z * b₀ z.2 *
        (d.drift z * b₀ z.1 + d.leverage z * Real.sqrt (b₀ z.1)) ∂d.timeMeasure.prod d.timeMeasure := by
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let K := fun z : ℝ × ℝ => W.weight z * b₀ z.2 *
    (d.drift z * b₀ z.1 + d.leverage z * Real.sqrt (b₀ z.1))
  let D := fun t => W.weight (t,t) * b₀ t * d.m t
  let ν := d.timeMeasure
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK : IntegrableOn K A (ν.prod ν) := by
    have hMeas : Measurable K :=
      (W.measurable_weight.mul (hb₀.comp measurable_snd)).mul
        ((d.measurable_drift.mul (hb₀.comp measurable_fst)).add
          (d.measurable_leverage.mul (Real.continuous_sqrt.measurable.comp (hb₀.comp measurable_fst))))
    refine Integrable.of_bound hMeas.aestronglyMeasurable
      (W.bound * d.bUpper * (d.driftUpper * d.bUpper + d.leverageUpper * Real.sqrt d.bUpper)) ?_
    have hLeft : ∀ᵐ z ∂ν.prod ν, z.1 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hRight : ∀ᵐ z ∂ν.prod ν, z.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ae_restrict_of_ae hLeft, ae_restrict_of_ae hRight, ae_restrict_mem hA]
      with z hzs hzt hz
    have hst : z.1 < z.2 := hz
    have hW := W.abs_weight_le z.1 z.2 hzs.1.le hst.le hzt.2
    have hB := d.drift_mem z.1 z.2 hzs.1.le hst.le hzt.2
    have hC := d.leverage_mem z.1 z.2 hzs.1.le hst.le hzt.2
    have hBs := hBand z.1 ⟨hzs.1.le,hzs.2⟩
    have hBt := hBand z.2 ⟨hzt.1.le,hzt.2⟩
    have hs₀ := d.bLower_pos.le.trans hBs.1
    have ht₀ := d.bLower_pos.le.trans hBt.1
    have hZ : 0 ≤ d.drift z * b₀ z.1 + d.leverage z * Real.sqrt (b₀ z.1) :=
      add_nonneg (mul_nonneg hB.1 hs₀) (mul_nonneg hC.1 (Real.sqrt_nonneg _))
    change ‖W.weight z * b₀ z.2 * (d.drift z * b₀ z.1 + d.leverage z * Real.sqrt (b₀ z.1))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_nonneg hZ]
    exact mul_le_mul (mul_le_mul hW hBt.2 ht₀ W.bound_nonneg)
      (add_le_add (mul_le_mul hB.2 hBs.2 hs₀ d.driftUpper_nonneg)
        (mul_le_mul hC.2 (Real.sqrt_le_sqrt hBs.2) (Real.sqrt_nonneg _) d.leverageUpper_nonneg))
      hZ (mul_nonneg W.bound_nonneg d.bUpper_pos.le)
  have hD : Integrable D ν := by
    have hMeas : Measurable D :=
      ((W.measurable_weight.comp (measurable_id.prodMk measurable_id)).mul hb₀).mul d.measurable_m
    refine Integrable.of_bound hMeas.aestronglyMeasurable (W.bound*d.bUpper*d.mUpper) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hBt := hBand t ⟨ht.1.le,ht.2⟩
    have hMt := d.m_mem t ⟨ht.1.le,ht.2⟩
    have ht₀ := d.bLower_pos.le.trans hBt.1
    have hm₀ := d.mLower_pos.le.trans hMt.1
    change ‖W.weight (t,t) * b₀ t * d.m t‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm₀, abs_of_nonneg ht₀]
    exact mul_le_mul (mul_le_mul (W.abs_weight_le t t ht.1.le le_rfl ht.2) hBt.2 ht₀ W.bound_nonneg)
      hMt.2 hm₀ (mul_nonneg W.bound_nonneg d.bUpper_pos.le)
  have hKt := hK.integrable_indicator hA
  have hSection : (∫ z in A, K z ∂ν.prod ν) = ∫ t, (∫ s, A.indicator K (s,t) ∂ν) ∂ν := by
    rw [← integral_indicator hA, integral_prod_symm _ hKt]
  have hInner {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
      (∫ s, A.indicator K (s,t) ∂ν) =
        b₀ t * (∫ s in 0..t, W.weight (s,t) *
          (d.drift (s,t) * b₀ s + d.leverage (s,t) * Real.sqrt (b₀ s))) := by
    change (∫ s, (Iio t).indicator (fun s => K (s,t)) s ∂ν) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hSet : Iio t ∩ Ioc 0 d.T = Ioo 0 t := by
      ext s
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,⟨h.1,h.2.le.trans ht.2⟩⟩⟩
    rw [hSet, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [K]
    ring
  change d.markedPriceLp W b = (∫ t, D t ∂ν) + ∫ z in A, K z ∂ν.prod ν
  have hKsec : Integrable (fun t => ∫ s, A.indicator K (s,t) ∂ν) ν :=
    hKt.swap.integral_prod_left
  rw [hSection, ← integral_add hD hKsec, markedPriceLp, integralLpTop_apply]
  apply integral_congr_ae
  filter_upwards [mulLpTop_ae ν b (d.markedFactorLp W b), hb,
    d.markedFactorLp_ae_eq W hb, ae_restrict_mem measurableSet_Ioc] with t hmul hBt hF ht
  dsimp only [D]
  rw [hmul, hBt, hF, hInner ht]
  ring

/-- The portfolio price is analytic in the positive bounded leverage
and hence in the local calibrated market rate. -/
theorem analyticAt_markedPriceLp (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) :
    AnalyticAt ℝ (d.markedPriceLp W) b := by
  have haS := (analyticAnd_hasFDerivAt_sqrtLpTop_pos d.timeMeasure b d.bLower_pos hb).1
  have haC : AnalyticAt ℝ (fun x =>
      (d.weightedLeverageKernel W).operator d.T_nonneg (sqrtLpTop d.timeMeasure x)) b :=
    ((d.weightedLeverageKernel W).operator d.T_nonneg).analyticAt _ |>.comp haS
  have haF : AnalyticAt ℝ (d.markedFactorLp W) b :=
    (analyticAt_const.add (((d.weightedDriftKernel W).operator d.T_nonneg).analyticAt b)).add haC
  have haProd : AnalyticAt ℝ (fun x => mulLpTop d.timeMeasure x (d.markedFactorLp W x)) b :=
    AnalyticAt.comp (f := fun x => (x,d.markedFactorLp W x))
      ((mulLpTop d.timeMeasure).analyticAt_bilinear (b,d.markedFactorLp W b)) (analyticAt_id.prod haF)
  exact (integralLpTop d.timeMeasure).analyticAt _ |>.comp haProd

/-- The derivative of the portfolio price in leverage coordinates. -/
noncomputable def markedPriceDerivativeLp (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) : TimeLinf d.T →L[ℝ] ℝ :=
  (integralLpTop d.timeMeasure).comp
    (mulLpTop d.timeMeasure (d.markedFactorLp W b) +
      mulLpTop d.timeMeasure b * ((d.weightedDriftKernel W).operator d.T_nonneg +
        (d.weightedLeverageKernel W).operator d.T_nonneg *
          sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb))

/-- The analytic portfolio map has the specified strict derivative. -/
theorem hasStrictFDerivAt_markedPriceLp (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) :
    HasStrictFDerivAt (d.markedPriceLp W) (d.markedPriceDerivativeLp W b hb) b := by
  let S := sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb
  let A := (d.weightedDriftKernel W).operator d.T_nonneg
  let B := (d.weightedLeverageKernel W).operator d.T_nonneg
  have hdS := (analyticAnd_hasFDerivAt_sqrtLpTop_pos d.timeMeasure b d.bLower_pos hb).2
  have hdF : HasFDerivAt (d.markedFactorLp W) (A+B*S) b :=
    (A.hasFDerivAt.const_add (d.diagonalWeightLp W)).add (B.hasFDerivAt.comp b hdS)
  have he : HasFDerivAt (d.markedPriceLp W) (d.markedPriceDerivativeLp W b hb) b := by
    refine ((integralLpTop d.timeMeasure).hasFDerivAt.comp b
      ((mulLpTop d.timeMeasure).hasFDerivAt_of_bilinear (hasFDerivAt_id b) hdF)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    have hm : mulLpTop d.timeMeasure (d.markedFactorLp W b) x =
        mulLpTop d.timeMeasure x (d.markedFactorLp W b) := by
      apply Lp.ext
      filter_upwards [mulLpTop_ae d.timeMeasure (d.markedFactorLp W b) x,
        mulLpTop_ae d.timeMeasure x (d.markedFactorLp W b)] with t h₁ h₂
      rw [h₁,h₂,mul_comm]
    change integralLpTop d.timeMeasure (mulLpTop d.timeMeasure b (A x+B (S x)) +
      mulLpTop d.timeMeasure x (d.markedFactorLp W b)) =
        integralLpTop d.timeMeasure (mulLpTop d.timeMeasure (d.markedFactorLp W b) x +
          mulLpTop d.timeMeasure b (A x+B (S x)))
    rw [hm, add_comm]
  exact (d.analyticAt_markedPriceLp W b hb).hasStrictFDerivAt.congr_fderiv he.fderiv

/-- The weighted ordered derivative in its ordinary interval-integral representation. -/
theorem weightedJacobianKernel_ae_eq {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (h : TimeLinf d.T) :
    ((((d.weightedDriftKernel W).operator d.T_nonneg h +
      (d.weightedLeverageKernel W).operator d.T_nonneg
        (sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb h)) : TimeLinf d.T) : ℝ → ℝ) =ᵐ[d.timeMeasure]
      fun t => ∫ s in 0..t, W.weight (s,t) * d.linearKernel b₀ s t * h s := by
  let S := sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb h
  let A := (d.weightedDriftKernel W).operator d.T_nonneg h
  let B := (d.weightedLeverageKernel W).operator d.T_nonneg S
  have hS : (S : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t => h t / (2 * Real.sqrt (b₀ t)) := by
    filter_upwards [sqrtDerivativeLpTop_ae d.timeMeasure b h d.bLower_pos hb, hRep] with t hs ht
    rw [show S t = h t / (2 * Real.sqrt (b t)) from hs, ht]
  filter_upwards [Lp.coeFn_add A B,
    (d.weightedDriftKernel W).operator_ae_eq_applyFun d.T_nonneg h,
    (d.weightedLeverageKernel W).operator_ae_eq_applyFun d.T_nonneg S,
    ae_restrict_mem measurableSet_Ioc] with t hSum ha hB ht
  change (A+B) t = _
  rw [hSum, Pi.add_apply, show A t = (d.weightedDriftKernel W).applyFun h t from ha,
    show B t = (d.weightedLeverageKernel W).applyFun S t from hB,
    (d.weightedDriftKernel W).applyFun_eq_intervalIntegral h ht,
    (d.weightedLeverageKernel W).applyFun_eq_intervalIntegral S ht]
  change (∫ s in 0..t, W.weight (s,t) * d.drift (s,t) * h s) +
    (∫ s in 0..t, W.weight (s,t) * d.leverage (s,t) * S s) = _
  have hDInt : IntervalIntegrable (fun s => W.weight (s,t) * d.drift (s,t) * h s) volume 0 t :=
    (d.weightedDriftKernel W).intervalIntegrable_slice (EventuallyEq.refl _ _) ht
  have hCInt : IntervalIntegrable (fun s =>
      W.weight (s,t) * d.leverage (s,t) * (h s / (2 * Real.sqrt (b₀ s)))) volume 0 t :=
    (d.weightedLeverageKernel W).intervalIntegrable_slice hS ht
  rw [d.weightedAction_congr_ae W hS ht d.leverage, ← intervalIntegral.integral_add hDInt hCInt]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [linearKernel]
  ring

/-- The differentiated portfolio price is a pairing against the
coefficient obtained by transposing the triangular kernel. -/
theorem markedPriceDerivativeLp_eq_transposed_kernel {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hb₀ : Measurable b₀) (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (h : TimeLinf d.T) :
    d.markedPriceDerivativeLp W b hb h = ∫ s,
      (W.weight (s,s) * d.m s +
        (∫ t in 0..s, W.weight (t,s) * (d.drift (t,s) * b₀ t + d.leverage (t,s) * Real.sqrt (b₀ t))) +
        (∫ t in s..d.T, W.weight (s,t) * b₀ t * d.linearKernel b₀ s t)) * h s ∂d.timeMeasure := by
  let ν := d.timeMeasure
  let S := sqrtDerivativeLpTop ν b d.bLower_pos hb h
  let G := (d.weightedDriftKernel W).operator d.T_nonneg h +
    (d.weightedLeverageKernel W).operator d.T_nonneg S
  let F := d.markedFactorLp W b
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let K := fun z : ℝ × ℝ => W.weight z * b₀ z.2 * d.linearKernel b₀ z.1 z.2 * h z.1
  let P := fun t => W.weight (t,t) * d.m t +
    (∫ s in 0..t, W.weight (s,t) * (d.drift (s,t) * b₀ s + d.leverage (s,t) * Real.sqrt (b₀ s)))
  let backward := fun s => ∫ t in s..d.T, W.weight (s,t) * b₀ t * d.linearKernel b₀ s t
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK : IntegrableOn K A (ν.prod ν) := by
    have hSqrt : Measurable (fun z : ℝ × ℝ => Real.sqrt (b₀ z.1)) :=
      Real.continuous_sqrt.measurable.comp (hb₀.comp measurable_fst)
    have hLinear : Measurable (fun z : ℝ × ℝ => d.linearKernel b₀ z.1 z.2) :=
      d.measurable_drift.add (d.measurable_leverage.div (measurable_const.mul hSqrt))
    have hMeas : AEStronglyMeasurable K (ν.prod ν) :=
      (((W.measurable_weight.mul (hb₀.comp measurable_snd)).mul hLinear).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable h).comp_fst
    refine Integrable.of_bound hMeas.restrict
      (W.bound * d.bUpper * d.kernelLipschitz * ‖h‖) ?_
    have hLeft : ∀ᵐ z ∂ν.prod ν, z.1 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hRight : ∀ᵐ z ∂ν.prod ν, z.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    have hNorm : ∀ᵐ z ∂ν.prod ν, ‖h z.1‖ ≤ ‖h‖ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_norm_le_norm_LpTop ν h)
    filter_upwards [ae_restrict_of_ae hLeft, ae_restrict_of_ae hRight, ae_restrict_of_ae hNorm,
      ae_restrict_mem hA] with z hzs hzt hNormz hz
    have hst : z.1 < z.2 := hz
    have hbt := hBand z.2 ⟨hzt.1.le,hzt.2⟩
    have hbs := hBand z.1 ⟨hzs.1.le,hzs.2⟩
    have hL := d.linearKernel_mem hzs.1.le hst.le hzt.2 hbs.1
    have hbₜ := d.bLower_pos.le.trans hbt.1
    have hM := W.abs_weight_le z.1 z.2 hzs.1.le hst.le hzt.2
    change ‖W.weight z * b₀ z.2 * d.linearKernel b₀ z.1 z.2 * h z.1‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hbₜ, abs_of_nonneg hL.1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hM hbt.2 hbₜ W.bound_nonneg) hL.2 hL.1
        (mul_nonneg W.bound_nonneg d.bUpper_pos.le)) (norm_nonneg _) |>.trans
          (mul_le_mul_of_nonneg_left hNormz
            (mul_nonneg (mul_nonneg W.bound_nonneg d.bUpper_pos.le) d.kernelLipschitz_nonneg))
  have hPrefix {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
      (∫ s, A.indicator K (s,t) ∂ν) =
        b₀ t * (∫ s in 0..t, W.weight (s,t) * d.linearKernel b₀ s t * h s) := by
    change (∫ s, (Iio t).indicator (fun s => K (s,t)) s ∂ν) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hSet : Iio t ∩ Ioc 0 d.T = Ioo 0 t := by
      ext s
      exact ⟨fun hs => ⟨hs.2.1,hs.1⟩, fun hs => ⟨hs.2,⟨hs.1,hs.2.le.trans ht.2⟩⟩⟩
    rw [hSet, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [K]
    ring
  have hSuffix {s : ℝ} (hs : s ∈ Ioc 0 d.T) :
      (∫ t, A.indicator K (s,t) ∂ν) = backward s * h s := by
    change (∫ t, (Ioi s).indicator (fun t => K (s,t)) t ∂ν) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hSet : Ioi s ∩ Ioc 0 d.T = Ioc s d.T := by
      ext t
      exact ⟨fun ht => ⟨ht.1,ht.2.2⟩, fun ht => ⟨ht.1,⟨hs.1.trans ht.1,ht.2⟩⟩⟩
    rw [hSet, ← intervalIntegral.integral_of_le hs.2]
    exact intervalIntegral.integral_mul_const (h s) (fun t => W.weight (s,t) * b₀ t * d.linearKernel b₀ s t)
  have hF : (F : ℝ → ℝ) =ᵐ[ν] P := d.markedFactorLp_ae_eq W hRep
  have hG := d.weightedJacobianKernel_ae_eq W hb hRep h
  have hKt := hK.integrable_indicator hA
  have hL : Integrable (fun s => P s * h s) ν := by
    refine ((Lp.memLp (mulLpTop ν F h)).integrable (by simp)).congr ?_
    filter_upwards [mulLpTop_ae ν F h,hF] with s hMul hFs
    rw [hMul,hFs]
  have hB : Integrable (fun s => backward s * h s) ν := by
    refine hKt.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hSuffix hs
  change integralLpTop ν (mulLpTop ν F h + mulLpTop ν b G) = ∫ s, (P s+backward s) * h s ∂ν
  rw [integralLpTop_apply, show (∫ s, (P s+backward s) * h s ∂ν) =
      (∫ s, P s * h s ∂ν) + ∫ s, backward s * h s ∂ν from by
        simp_rw [add_mul]
        exact integral_add hL hB]
  calc
    _ = (∫ s, P s * h s ∂ν) + (∫ t, (∫ s, A.indicator K (s,t) ∂ν) ∂ν) := by
      have hOut : Integrable (fun t => ∫ s, A.indicator K (s,t) ∂ν) ν :=
        hKt.swap.integral_prod_left
      rw [← integral_add hL hOut]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add (mulLpTop ν F h) (mulLpTop ν b G),
        mulLpTop_ae ν F h, mulLpTop_ae ν b G,hF,hRep,hG,ae_restrict_mem measurableSet_Ioc]
        with t hSum hM₁ hM₂ hFt hBt hGt ht
      rw [hSum,Pi.add_apply,hM₁,hM₂,hFt,hBt,show G t = ∫ s in 0..t,
        W.weight (s,t) * d.linearKernel b₀ s t * h s from hGt,hPrefix ht]
    _ = (∫ s, P s * h s ∂ν) + (∫ s, backward s * h s ∂ν) := by
      rw [← integral_prod_symm _ hKt, integral_prod _ hKt]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hSuffix hs

private noncomputable def weightedLinearKernel (b : ℝ → ℝ) (hb : Measurable b)
    (hBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper) : BoundedVolterraKernel d.T where
  kernel := fun z => W.weight z * b z.2 * d.linearKernel b z.1 z.2
  measurable_kernel :=
    (W.measurable_weight.mul (hb.comp measurable_snd)).mul
      (d.measurable_drift.add (d.measurable_leverage.div
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp (hb.comp measurable_fst)))))
  bound := W.bound * d.bUpper * d.kernelLipschitz
  bound_nonneg := mul_nonneg (mul_nonneg W.bound_nonneg d.bUpper_pos.le) d.kernelLipschitz_nonneg
  kernel_le s t hs hst ht := by
    have hbs := hBand s ⟨hs.le,hst.le.trans ht⟩
    have hbt := hBand t ⟨hs.le.trans hst.le,ht⟩
    have hbt₀ := d.bLower_pos.le.trans hbt.1
    have hK := d.linearKernel_mem hs.le hst.le ht hbs.1
    rw [abs_mul, abs_mul, abs_of_nonneg hbt₀, abs_of_nonneg hK.1]
    exact mul_le_mul (mul_le_mul (W.abs_weight_le s t hs.le hst.le ht) hbt.2 hbt₀ W.bound_nonneg)
      hK.2 hK.1 (mul_nonneg W.bound_nonneg d.bUpper_pos.le)

/-- The bounded source in the backward adjoint for a marked portfolio. -/
noncomputable def markedPriceSourceLp (b : TimeLinf d.T)
    (b₀ : ℝ → ℝ) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) : TimeLinf d.T :=
  d.markedFactorLp W b + (d.weightedLinearKernel W b₀ hb₀ hBand).backwardOperator d.T_nonneg
    (oneLpTop d.timeMeasure)

theorem markedPriceSourceLp_ae_eq {b : TimeLinf d.T} {b₀ : ℝ → ℝ}
    (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    (d.markedPriceSourceLp W b b₀ hb₀ hBand : ℝ → ℝ) =ᵐ[d.timeMeasure] fun s =>
      W.weight (s,s) * d.m s +
        (∫ t in 0..s, W.weight (t,s) * (d.drift (t,s) * b₀ t + d.leverage (t,s) * Real.sqrt (b₀ t))) +
        (∫ t in s..d.T, W.weight (s,t) * b₀ t * d.linearKernel b₀ s t) := by
  let K := d.weightedLinearKernel W b₀ hb₀ hBand
  let v := oneLpTop d.timeMeasure
  let A := K.backwardOperator d.T_nonneg v
  let F := d.markedFactorLp W b
  filter_upwards [Lp.coeFn_add F A, d.markedFactorLp_ae_eq W hRep,
    K.backwardOperator_ae_eq d.T_nonneg v, ae_restrict_mem measurableSet_Ioc] with t hs hF hA ht
  change (F+A) t = _
  rw [hs, Pi.add_apply, show F t = _ from hF, show A t = _ from hA]
  congr 1
  rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
  apply integral_congr_ae
  have hν : volume.restrict (Ioc t d.T) ≤ d.timeMeasure :=
    Measure.restrict_mono (Ioc_subset_Ioc_left ht.1.le) le_rfl
  filter_upwards [(oneLpTop_ae d.timeMeasure).filter_mono (ae_mono hν)] with r hr
  change K.kernel (t,r) * v r = _
  rw [show v r = 1 from hr, mul_one]
  rfl

/-- The derivative in leverage coordinates is integration against the
source of the backward adjoint. -/
theorem markedPriceDerivativeLp_eq_source_pairing {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (h : TimeLinf d.T) :
    d.markedPriceDerivativeLp W b hb h =
      ∫ t, d.markedPriceSourceLp W b b₀ hb₀ hBand t * h t ∂d.timeMeasure := by
  rw [d.markedPriceDerivativeLp_eq_transposed_kernel W hb hRep hb₀ hBand h]
  apply integral_congr_ae
  filter_upwards [d.markedPriceSourceLp_ae_eq W hRep hb₀ hBand] with t ht
  rw [ht]

/-- The analytically calibrated market prices are analytic for every
signed observation kernel with the stated bound. -/
theorem exists_analytic_markedPrice_calibration {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    ∃ calibrate : TimeLinf d.T → TimeLinf d.T,
      calibrate (d.marketRateLp b) = b ∧
      AnalyticAt ℝ (d.markedPriceLp W ∘ calibrate) (d.marketRateLp b) ∧
      (∀ᶠ g in 𝓝 (d.marketRateLp b), d.marketRateLp (calibrate g) = g ∧
        ∀ᵐ t ∂d.timeMeasure, 0 < calibrate g t) := by
  obtain ⟨calibrate, L, he, ha, _, _, hBal⟩ :=
    d.exists_analytic_marketRateLp_localInverse hb hRep hb₀ hBand
  refine ⟨calibrate,he,?_ ,hBal⟩
  exact ((he.symm ▸ d.analyticAt_markedPriceLp W b hb) :
    AnalyticAt ℝ (d.markedPriceLp W) (calibrate (d.marketRateLp b))).comp ha

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
