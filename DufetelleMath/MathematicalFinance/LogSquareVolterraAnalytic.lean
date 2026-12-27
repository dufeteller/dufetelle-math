/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedVolterraOperator
import Foundations.Analysis.LpTopPositive
import DufetelleMath.MathematicalFinance.LogSquareVolterraLinearization

/-! The Volterra market map as an analytic map on bounded time classes. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

namespace LogSquareVolterraData

variable (d : LogSquareVolterraData)

/-- Lebesgue measure on the calibration horizon. -/
noncomputable abbrev timeMeasure := volume.restrict (Ioc 0 d.T)

private theorem mean_memLp : MemLp d.m ∞ d.timeMeasure := by
  refine memLp_top_of_bound d.measurable_m.aestronglyMeasurable d.mUpper ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hm := d.m_mem t ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (d.mLower_pos.le.trans hm.1)]
  exact hm.2

private noncomputable def meanLp : TimeLinf d.T := d.mean_memLp.toLp d.m

private def driftKernel : BoundedVolterraKernel d.T where
  kernel := d.drift
  measurable_kernel := d.measurable_drift
  bound := d.driftUpper
  bound_nonneg := d.driftUpper_nonneg
  kernel_le s t hs hst ht := by
    have h := d.drift_mem s t hs.le hst.le ht
    simpa only [abs_of_nonneg h.1] using h.2

private def leverageKernel : BoundedVolterraKernel d.T where
  kernel := d.leverage
  measurable_kernel := d.measurable_leverage
  bound := d.leverageUpper
  bound_nonneg := d.leverageUpper_nonneg
  kernel_le s t hs hst ht := by
    have h := d.leverage_mem s t hs.le hst.le ht
    simpa only [abs_of_nonneg h.1] using h.2

private noncomputable def driftLp : TimeLinf d.T →L[ℝ] TimeLinf d.T :=
  d.driftKernel.operator d.T_nonneg

private noncomputable def leverageLp : TimeLinf d.T →L[ℝ] TimeLinf d.T :=
  d.leverageKernel.operator d.T_nonneg

/-- The factor multiplying leverage in the log-square maturity rate,
interpreted on bounded time classes. -/
noncomputable def rateFactorLp (b : TimeLinf d.T) : TimeLinf d.T :=
  d.meanLp + d.driftLp b + d.leverageLp (sqrtLpTop d.timeMeasure b)

/-- The maturity-rate market map on the space of bounded leverage classes. -/
noncomputable def marketRateLp (b : TimeLinf d.T) : TimeLinf d.T :=
  mulLpTop d.timeMeasure b (d.rateFactorLp b)

private theorem integral_action_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[d.timeMeasure] g)
    {t : ℝ} (ht : t ∈ Ioc 0 d.T) (K : ℝ × ℝ → ℝ) :
    (∫ s in 0..t, K (s,t) * f s) = ∫ s in 0..t, K (s,t) * g s := by
  rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
  apply integral_congr_ae
  have hν : volume.restrict (Ioc 0 t) ≤ d.timeMeasure :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  filter_upwards [h.filter_mono (ae_mono hν)] with s hst
  rw [hst]

/-- The bounded-class factor is represented by the same chronological
integral as in the measurable Volterra equation. -/
theorem rateFactorLp_ae_eq {b : TimeLinf d.T} {b₀ : ℝ → ℝ} (hb : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) :
    (d.rateFactorLp b : ℝ → ℝ) =ᵐ[d.timeMeasure] d.rateFactor b₀ := by
  let c := sqrtLpTop d.timeMeasure b
  let B := d.driftLp b
  let C := d.leverageLp c
  have hC : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t => Real.sqrt (b₀ t) :=
    (sqrtLpTop_ae d.timeMeasure b).trans (hb.fun_comp Real.sqrt)
  filter_upwards [Lp.coeFn_add (d.meanLp+B) C, Lp.coeFn_add d.meanLp B, d.mean_memLp.coeFn_toLp,
    d.driftKernel.operator_ae_eq_applyFun d.T_nonneg b,
    d.leverageKernel.operator_ae_eq_applyFun d.T_nonneg c,
    ae_restrict_mem measurableSet_Ioc] with t hSum hMB hM hB hL ht
  change (d.meanLp+B+C) t = _
  rw [hSum, Pi.add_apply, hMB, Pi.add_apply, show d.meanLp t = d.m t from hM,
    show B t = d.driftKernel.applyFun b t from hB,
    show C t = d.leverageKernel.applyFun c t from hL,
    d.driftKernel.applyFun_eq_intervalIntegral b ht, d.leverageKernel.applyFun_eq_intervalIntegral c ht]
  change d.m t + (∫ s in 0..t, d.drift (s,t) * b s) +
    (∫ s in 0..t, d.leverage (s,t) * c s) = _
  rw [d.integral_action_congr_ae hb ht d.drift, d.integral_action_congr_ae hC ht d.leverage, add_assoc,
    ← intervalIntegral.integral_add]
  · rfl
  · exact d.driftKernel.intervalIntegrable_slice hb ht
  · exact d.leverageKernel.intervalIntegrable_slice hC ht

/-- The market rate agrees with the pointwise product with its rate
factor, in terms of any measurable representative in the band. -/
theorem marketRateLp_ae_eq {b : TimeLinf d.T} {b₀ : ℝ → ℝ} (hb : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) :
    (d.marketRateLp b : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t => b₀ t * d.rateFactor b₀ t := by
  filter_upwards [mulLpTop_ae d.timeMeasure b (d.rateFactorLp b), hb, d.rateFactorLp_ae_eq hb]
    with t hm hbt ht
  change (mulLpTop d.timeMeasure b (d.rateFactorLp b)) t = _
  rw [hm, hbt, ht]

/-- The derivative of the market map, written as the sum of its
diagonal multiplier and its ordered part. -/
noncomputable def jacobianLp (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) : TimeLinf d.T →L[ℝ] TimeLinf d.T :=
  mulLpTop d.timeMeasure (d.rateFactorLp b) + mulLpTop d.timeMeasure b *
    (d.driftLp + d.leverageLp * sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb)

/-- The market map is analytic and its Jacobian is its actual strict
Fréchet derivative. -/
theorem analyticAnd_hasStrictFDerivAt_marketRateLp (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) :
    AnalyticAt ℝ d.marketRateLp b ∧ HasStrictFDerivAt d.marketRateLp (d.jacobianLp b hb) b := by
  let S := sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb
  obtain ⟨haS,hdS⟩ := analyticAnd_hasFDerivAt_sqrtLpTop_pos d.timeMeasure b d.bLower_pos hb
  have haC : AnalyticAt ℝ (fun x => d.leverageLp (sqrtLpTop d.timeMeasure x)) b :=
    (d.leverageLp.analyticAt _).comp haS
  have haF : AnalyticAt ℝ d.rateFactorLp b := (analyticAt_const.add (d.driftLp.analyticAt b)).add haC
  have ha : AnalyticAt ℝ d.marketRateLp b :=
    AnalyticAt.comp (f := fun x => (x, d.rateFactorLp x))
      ((mulLpTop d.timeMeasure).analyticAt_bilinear (b,d.rateFactorLp b)) (analyticAt_id.prod haF)
  have hdF : HasFDerivAt d.rateFactorLp (d.driftLp + d.leverageLp * S) b :=
    (d.driftLp.hasFDerivAt.const_add d.meanLp).add (d.leverageLp.hasFDerivAt.comp b hdS)
  have hd : HasFDerivAt d.marketRateLp (d.jacobianLp b hb) b := by
    refine ((mulLpTop d.timeMeasure).hasFDerivAt_of_bilinear (hasFDerivAt_id b) hdF).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    have he : mulLpTop d.timeMeasure (d.rateFactorLp b) x = mulLpTop d.timeMeasure x (d.rateFactorLp b) := by
      apply Lp.ext
      filter_upwards [mulLpTop_ae d.timeMeasure (d.rateFactorLp b) x,
        mulLpTop_ae d.timeMeasure x (d.rateFactorLp b)] with t h₁ h₂
      rw [h₁,h₂,mul_comm]
    change mulLpTop d.timeMeasure b (d.driftLp x + d.leverageLp (S x)) +
      mulLpTop d.timeMeasure x (d.rateFactorLp b) =
      mulLpTop d.timeMeasure (d.rateFactorLp b) x +
        mulLpTop d.timeMeasure b (d.driftLp x + d.leverageLp (S x))
    rw [he, add_comm]
  exact ⟨ha, ha.hasStrictFDerivAt.congr_fderiv hd.fderiv⟩

/-- The strict derivative equals the chronological formula with the
linearized kernel. Its test direction can be any essentially bounded
time class. -/
theorem jacobianLp_ae_eq {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (h : TimeLinf d.T) :
    (d.jacobianLp b hb h : ℝ → ℝ) =ᵐ[d.timeMeasure] d.linearMarketRate b₀ h := by
  let S := sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb h
  let A := d.driftLp h
  let B := d.leverageLp S
  have hS : (S : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t => h t / (2 * Real.sqrt (b₀ t)) := by
    filter_upwards [sqrtDerivativeLpTop_ae d.timeMeasure b h d.bLower_pos hb, hRep] with t hs ht
    rw [show S t = h t / (2 * Real.sqrt (b t)) from hs, ht]
  filter_upwards [Lp.coeFn_add (mulLpTop d.timeMeasure (d.rateFactorLp b) h)
      (mulLpTop d.timeMeasure b (A+B)),
    mulLpTop_ae d.timeMeasure (d.rateFactorLp b) h,
    mulLpTop_ae d.timeMeasure b (A+B), Lp.coeFn_add A B,
    d.rateFactorLp_ae_eq hRep, hRep,
    d.driftKernel.operator_ae_eq_applyFun d.T_nonneg h,
    d.leverageKernel.operator_ae_eq_applyFun d.T_nonneg S,
    ae_restrict_mem measurableSet_Ioc] with t hSum hd hn hab hF hbt ha hB ht
  change (mulLpTop d.timeMeasure (d.rateFactorLp b) h + mulLpTop d.timeMeasure b (A+B)) t = _
  rw [hSum, Pi.add_apply, hd, hn, hab, Pi.add_apply, hF, hbt,
    show A t = d.driftKernel.applyFun h t from ha, show B t = d.leverageKernel.applyFun S t from hB,
    d.driftKernel.applyFun_eq_intervalIntegral h ht, d.leverageKernel.applyFun_eq_intervalIntegral S ht]
  change d.rateFactor b₀ t * h t +
    b₀ t * ((∫ s in 0..t, d.drift (s,t) * h s) + ∫ s in 0..t, d.leverage (s,t) * S s) = _
  have hDInt : IntervalIntegrable (fun s => d.drift (s,t) * h s) volume 0 t :=
    d.driftKernel.intervalIntegrable_slice (EventuallyEq.refl _ _) ht
  have hLInt : IntervalIntegrable (fun s => d.leverage (s,t) * (h s / (2 * Real.sqrt (b₀ s)))) volume 0 t :=
    d.leverageKernel.intervalIntegrable_slice hS ht
  rw [d.integral_action_congr_ae hS ht d.leverage, ← intervalIntegral.integral_add hDInt hLInt,
    linearMarketRate]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [linearKernel]
  ring

/-- Normalized Volterra kernel after division by the rate factor at
the receiving time. -/
noncomputable def normalizedJacobianKernel (b f : ℝ → ℝ)
    (hb : Measurable b) (hf : Measurable f)
    (hBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hfLower : ∀ t ∈ Icc 0 d.T, d.mLower ≤ f t) : BoundedVolterraKernel d.T where
  kernel := fun z => (b z.2 / f z.2) * d.linearKernel b z.1 z.2
  measurable_kernel :=
    ((hb.comp measurable_snd).div (hf.comp measurable_snd)).mul
      (d.measurable_drift.add (d.measurable_leverage.div
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp (hb.comp measurable_fst)))))
  bound := d.bUpper * d.kernelLipschitz / d.mLower
  bound_nonneg := div_nonneg (mul_nonneg d.bUpper_pos.le d.kernelLipschitz_nonneg) d.mLower_pos.le
  kernel_le s t hs hst ht := by
    have hbt := hBand t ⟨hs.le.trans hst.le, ht⟩
    have hbs := hBand s ⟨hs.le, hst.le.trans ht⟩
    have hft := hfLower t ⟨hs.le.trans hst.le, ht⟩
    have hK := d.linearKernel_mem hs.le hst.le ht hbs.1
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (d.bLower_pos.le.trans hbt.1)
      (d.mLower_pos.le.trans hft)) hK.1)]
    calc
      _ ≤ (d.bUpper / d.mLower) * d.kernelLipschitz :=
        mul_le_mul (div_le_div₀ d.bUpper_pos.le hbt.2 d.mLower_pos hft) hK.2 hK.1
          (div_nonneg d.bUpper_pos.le d.mLower_pos.le)
      _ = _ := by ring

/-- The actual Jacobian factors into the positive rate multiplier
and the identity plus a bounded Volterra operator. -/
theorem jacobianLp_eq_normalized {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ f : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hb₀ : Measurable b₀) (hf : Measurable f)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hfLower : ∀ t ∈ Icc 0 d.T, d.mLower ≤ f t)
    (he : EqOn f (d.rateFactor b₀) (Icc 0 d.T)) :
    d.jacobianLp b hb = mulLpTop d.timeMeasure (d.rateFactorLp b) *
      (1+(d.normalizedJacobianKernel b₀ f hb₀ hf hBand hfLower).operator d.T_nonneg) := by
  let K := d.normalizedJacobianKernel b₀ f hb₀ hf hBand hfLower
  let A := K.operator d.T_nonneg
  let F := d.rateFactorLp b
  let D := mulLpTop d.timeMeasure F
  have hF : (F : ℝ → ℝ) =ᵐ[d.timeMeasure] f := by
    filter_upwards [d.rateFactorLp_ae_eq hRep, ae_restrict_mem measurableSet_Ioc] with t ht htI
    exact ht.trans (he ⟨htI.1.le, htI.2⟩).symm
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [d.jacobianLp_ae_eq hb hRep v, hF, ae_restrict_mem measurableSet_Ioc,
    mulLpTop_ae d.timeMeasure F (v+A v), Lp.coeFn_add v (A v),
    K.operator_ae_eq_applyFun d.T_nonneg v] with t hj ht htm hD hA hK
  change d.jacobianLp b hb v t = D (v+A v) t
  rw [hj, show D (v+A v) t = F t * (v+A v) t from hD, hA, Pi.add_apply, ht,
    show A v t = K.applyFun v t from hK, K.applyFun_eq_intervalIntegral v htm, linearMarketRate,
    ← he ⟨htm.1.le,htm.2⟩]
  change f t * v t + b₀ t * (∫ s in 0..t, d.linearKernel b₀ s t * v s) =
    f t * (v t + ∫ s in 0..t, ((b₀ t/f t) * d.linearKernel b₀ s t) * v s)
  simp_rw [mul_assoc (b₀ t/f t), intervalIntegral.integral_const_mul, mul_add, ← mul_assoc (f t)]
  rw [mul_comm (f t) (b₀ t/f t), div_mul_cancel₀ _ (d.mLower_pos.trans_le
    (hfLower t ⟨htm.1.le,htm.2⟩)).ne']

/-- On the positive leverage band the strict derivative has a bounded
inverse on the full horizon. Its norm has the exact exponential
resolvent bound of Theorem 22.2. -/
theorem exists_equiv_jacobianLp {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    ∃ J : TimeLinf d.T ≃L[ℝ] TimeLinf d.T,
      (J : TimeLinf d.T →L[ℝ] TimeLinf d.T) = d.jacobianLp b hb ∧
      ‖(J.symm : TimeLinf d.T →L[ℝ] TimeLinf d.T)‖ ≤
        d.mLower⁻¹ * Real.exp (d.T * d.bUpper * d.kernelLipschitz / d.mLower) := by
  obtain ⟨f, hf, he⟩ := d.exists_measurable_rateFactor_eq hb₀
  have hfLower (t : ℝ) (ht : t ∈ Icc 0 d.T) : d.mLower ≤ f t := by
    rw [he ht]
    exact (d.rateFactor_mem hb₀ (fun s hs =>
      ⟨d.bLower_pos.le.trans (hBand s hs).1,(hBand s hs).2⟩) ht).1
  let K := d.normalizedJacobianKernel b₀ f hb₀ hf hBand hfLower
  let A := K.operator d.T_nonneg
  let F := d.rateFactorLp b
  let D := mulLpTop d.timeMeasure F
  have hF : (F : ℝ → ℝ) =ᵐ[d.timeMeasure] f := by
    filter_upwards [d.rateFactorLp_ae_eq hRep, ae_restrict_mem measurableSet_Ioc] with t ht htI
    exact ht.trans (he ⟨htI.1.le,htI.2⟩).symm
  have hF₀ : ∀ᵐ t ∂d.timeMeasure, d.mLower ≤ F t := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioc] with t ht htI
    rw [ht]
    exact hfLower t ⟨htI.1.le,htI.2⟩
  let E := mulLpTop d.timeMeasure (positiveInvLpTop d.timeMeasure F d.mLower_pos hF₀)
  obtain ⟨hDE,hED⟩ := mulLpTop_positiveInv_inverse d.timeMeasure F d.mLower_pos hF₀
  have hFactor : d.jacobianLp b hb = D * (1+A) :=
    d.jacobianLp_eq_normalized hb hRep hb₀ hf hBand hfLower he
  obtain ⟨S,hAS,hSA,hS⟩ := K.exists_resolvent d.T_nonneg
  let J := d.jacobianLp b hb
  let R := S*E
  have hJR : J*R = 1 := by
    change d.jacobianLp b hb * (S*E) = 1
    rw [hFactor, mul_assoc, ← mul_assoc (1+A), hAS, one_mul, hDE]
  have hRJ : R*J = 1 := by
    change (S*E) * d.jacobianLp b hb = 1
    rw [hFactor, mul_assoc S, ← mul_assoc E, hED, one_mul, hSA]
  let JEquiv : TimeLinf d.T ≃L[ℝ] TimeLinf d.T := {
    toLinearEquiv := { J.toLinearMap with
      invFun := R
      left_inv := fun v => congrArg (fun L : TimeLinf d.T →L[ℝ] TimeLinf d.T => L v) hRJ
      right_inv := fun v => congrArg (fun L : TimeLinf d.T →L[ℝ] TimeLinf d.T => L v) hJR }
    continuous_toFun := J.continuous
    continuous_invFun := R.continuous }
  have hE : ‖E‖ ≤ d.mLower⁻¹ :=
    (norm_mulLpTop_apply_le _ _).trans (norm_positiveInvLpTop_le _ _ d.mLower_pos hF₀)
  refine ⟨JEquiv,rfl,?_⟩
  change ‖R‖ ≤ _
  calc
    _ ≤ ‖S‖ * ‖E‖ := norm_mul_le _ _
    _ ≤ Real.exp (K.bound*d.T) * d.mLower⁻¹ :=
      mul_le_mul hS hE (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_comm]
      congr 2
      change d.bUpper * d.kernelLipschitz / d.mLower * d.T =
        d.T * d.bUpper * d.kernelLipschitz / d.mLower
      ring

/-- The selected positive branch has a real-analytic local inverse in
bounded market-rate coordinates. The differential is the inverse
Jacobian and has the explicit resolvent bound. -/
theorem exists_analytic_marketRateLp_localInverse {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    ∃ (calibrate : TimeLinf d.T → TimeLinf d.T) (L : TimeLinf d.T →L[ℝ] TimeLinf d.T),
      calibrate (d.marketRateLp b) = b ∧ AnalyticAt ℝ calibrate (d.marketRateLp b) ∧
      HasStrictFDerivAt calibrate L (d.marketRateLp b) ∧
      ‖L‖ ≤ d.mLower⁻¹ * Real.exp (d.T * d.bUpper * d.kernelLipschitz / d.mLower) ∧
      (∀ᶠ g in 𝓝 (d.marketRateLp b), d.marketRateLp (calibrate g) = g ∧
        ∀ᵐ t ∂d.timeMeasure, 0 < calibrate g t) := by
  obtain ⟨J, hJ, hNorm⟩ := d.exists_equiv_jacobianLp hb hRep hb₀ hBand
  obtain ⟨ha, hd⟩ := d.analyticAnd_hasStrictFDerivAt_marketRateLp b hb
  have hdJ : HasStrictFDerivAt d.marketRateLp (J : TimeLinf d.T →L[ℝ] TimeLinf d.T) b := hJ ▸ hd
  refine ⟨hdJ.localInverse d.marketRateLp J b, J.symm, hdJ.localInverse_apply_image,
    analyticAt_localInverse_of_strict ha hdJ, hdJ.to_localInverse, hNorm, ?_⟩
  let cal := hdJ.localInverse d.marketRateLp J b
  have hNear : ∀ᶠ g in 𝓝 (d.marketRateLp b), cal g ∈ Metric.ball b d.bLower :=
    hdJ.localInverse_tendsto.eventually (Metric.ball_mem_nhds b d.bLower_pos)
  filter_upwards [hdJ.eventually_right_inverse, hNear] with g hRight hClose
  refine ⟨hRight, ?_⟩
  have hSmall : ‖cal g-b‖ < d.bLower := by
    simpa only [Metric.mem_ball, dist_eq_norm_sub] using hClose
  filter_upwards [ae_norm_le_norm_LpTop d.timeMeasure (cal g-b), Lp.coeFn_sub (cal g) b, hb]
    with t ht ht' hbt
  rw [ht', Pi.sub_apply, Real.norm_eq_abs] at ht
  change 0 < cal g t
  linarith only [(abs_le.mp ht).1, hbt, hSmall]

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
