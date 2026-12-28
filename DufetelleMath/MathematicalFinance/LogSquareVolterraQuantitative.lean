/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraAnalytic

/-! Quantitative estimates along the positive log-square Volterra branch. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

namespace LogSquareVolterraData
variable (d : LogSquareVolterraData)

private noncomputable def secantKernel (b c : ℝ → ℝ) (s t : ℝ) : ℝ :=
  d.drift (s,t) + d.leverage (s,t) / (Real.sqrt (b s) + Real.sqrt (c s))

private theorem secantKernel_mem {b c : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d.T)
    (hb : d.bLower ≤ b s) (hc : d.bLower ≤ c s) :
    d.secantKernel b c s t ∈ Icc 0 d.kernelLipschitz := by
  have hB := d.drift_mem s t hs hst ht
  have hC := d.leverage_mem s t hs hst ht
  have hDen : 0 < 2 * Real.sqrt d.bLower := by have := Real.sqrt_pos.mpr d.bLower_pos; positivity
  have hDen' : 2 * Real.sqrt d.bLower ≤ Real.sqrt (b s) + Real.sqrt (c s) := by
    linarith only [Real.sqrt_le_sqrt hb, Real.sqrt_le_sqrt hc]
  exact ⟨add_nonneg hB.1 (div_nonneg hC.1 (hDen.le.trans hDen')),
    add_le_add hB.2 (div_le_div₀ d.leverageUpper_nonneg hC.2 hDen hDen')⟩

private theorem rateFactor_sub_eq_secant {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.rateFactor c t - d.rateFactor b t = ∫ s in 0..t, d.secantKernel b c s t * (c s-b s) := by
  have hIb := d.intervalIntegrable_kernel hb
    (fun s hs => ⟨d.bLower_pos.le.trans (hbBand s hs).1,(hbBand s hs).2⟩) ht
  have hIc := d.intervalIntegrable_kernel hc
    (fun s hs => ⟨d.bLower_pos.le.trans (hcBand s hs).1,(hcBand s hs).2⟩) ht
  unfold rateFactor
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hIc hIb]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc 0 d.T := ⟨hs.1,hs.2.trans ht.2⟩
  have hb₀ := d.bLower_pos.trans_le (hbBand s hs').1
  have hc₀ := d.bLower_pos.trans_le (hcBand s hs').1
  have hDen := add_pos (Real.sqrt_pos.mpr hb₀) (Real.sqrt_pos.mpr hc₀)
  have he : Real.sqrt (c s) - Real.sqrt (b s) =
      (c s-b s)/(Real.sqrt (b s)+Real.sqrt (c s)) :=
    (eq_div_iff hDen.ne').mpr (by nlinarith only [Real.sq_sqrt hb₀.le,Real.sq_sqrt hc₀.le])
  dsimp only [secantKernel]
  rw [show (d.drift (s,t) * c s + d.leverage (s,t) * Real.sqrt (c s)) -
      (d.drift (s,t) * b s + d.leverage (s,t) * Real.sqrt (b s)) =
      d.drift (s,t) * (c s-b s) + d.leverage (s,t) * (Real.sqrt (c s)-Real.sqrt (b s)) from by ring,
    he]
  ring

private noncomputable def normalizedSecantKernel (b c f : ℝ → ℝ)
    (hb : Measurable b) (hc : Measurable c) (hf : Measurable f)
    (hbBand : ∀ t ∈ Icc 0 d.T, b t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c t ∈ Icc d.bLower d.bUpper)
    (hFLower : ∀ t ∈ Icc 0 d.T, d.mLower ≤ f t) :
    BoundedVolterraKernel d.T where
  kernel := fun z => (b z.2 / f z.2) * d.secantKernel b c z.1 z.2
  measurable_kernel :=
    ((hb.comp measurable_snd).div (hf.comp measurable_snd)).mul
      (d.measurable_drift.add (d.measurable_leverage.div
        ((Real.continuous_sqrt.measurable.comp (hb.comp measurable_fst)).add
          (Real.continuous_sqrt.measurable.comp (hc.comp measurable_fst)))))
  bound := d.bUpper * d.kernelLipschitz / d.mLower
  bound_nonneg := div_nonneg (mul_nonneg d.bUpper_pos.le d.kernelLipschitz_nonneg) d.mLower_pos.le
  kernel_le s t hs hst ht := by
    have hbt := hbBand t ⟨hs.le.trans hst.le,ht⟩
    have hbs := hbBand s ⟨hs.le,hst.le.trans ht⟩
    have hcs := hcBand s ⟨hs.le,hst.le.trans ht⟩
    have hft := hFLower t ⟨hs.le.trans hst.le,ht⟩
    have hK := d.secantKernel_mem hs.le hst.le ht hbs.1 hcs.1
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (d.bLower_pos.le.trans hbt.1)
      (d.mLower_pos.le.trans hft)) hK.1)]
    calc
      _ ≤ (d.bUpper / d.mLower) * d.kernelLipschitz :=
        mul_le_mul (div_le_div₀ d.bUpper_pos.le hbt.2 d.mLower_pos hft) hK.2 hK.1
          (div_nonneg d.bUpper_pos.le d.mLower_pos.le)
      _ = _ := by ring

/-- Two positive leverages in a common band satisfy the exact global
inverse Lipschitz bound in maturity-rate coordinates. The normalized
secant kernel has the same factorial bounds as the Jacobian. -/
theorem norm_leverage_sub_le_marketRateLp_sub {b c : TimeLinf d.T}
    {b₀ c₀ : ℝ → ℝ} (hb : Measurable b₀) (hc : Measurable c₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper) :
    ‖c-b‖ ≤ (d.mLower⁻¹ * Real.exp (d.T*d.bUpper*d.kernelLipschitz/d.mLower)) *
      ‖d.marketRateLp c-d.marketRateLp b‖ := by
  let ν := d.timeMeasure
  obtain ⟨f,hf,he⟩ := d.exists_measurable_rateFactor_eq hc
  have hfLower (t : ℝ) (ht : t ∈ Icc 0 d.T) : d.mLower ≤ f t := by
    rw [he ht]
    exact (d.rateFactor_mem hc (fun s hs =>
      ⟨d.bLower_pos.le.trans (hcBand s hs).1,(hcBand s hs).2⟩) ht).1
  let K := d.normalizedSecantKernel b₀ c₀ f hb hc hf hbBand hcBand hfLower
  let A := K.operator d.T_nonneg
  let F := d.rateFactorLp c
  let D := mulLpTop ν F
  have hF : (F : ℝ → ℝ) =ᵐ[ν] f := by
    filter_upwards [d.rateFactorLp_ae_eq hcRep, ae_restrict_mem measurableSet_Ioc] with t ht htI
    exact ht.trans (he ⟨htI.1.le,htI.2⟩).symm
  have hF₀ : ∀ᵐ t ∂ν, d.mLower ≤ F t := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioc] with t ht htI
    rw [ht]
    exact hfLower t ⟨htI.1.le,htI.2⟩
  let E := mulLpTop ν (positiveInvLpTop ν F d.mLower_pos hF₀)
  obtain ⟨_,hED⟩ := mulLpTop_positiveInv_inverse ν F d.mLower_pos hF₀
  let δ : TimeLinf d.T := c-b
  let Δ : TimeLinf d.T := d.marketRateLp c-d.marketRateLp b
  have hδ : (δ : ℝ → ℝ) =ᵐ[ν] fun t => c₀ t-b₀ t := by
    filter_upwards [Lp.coeFn_sub c b, hbRep, hcRep] with t ht hbt hct
    rw [ht,Pi.sub_apply,hbt,hct]
  have hFactor : Δ = D (δ+A δ) := by
    apply Lp.ext
    have hKernel := K.operator_ae_eq_applyFun d.T_nonneg δ
    filter_upwards [Lp.coeFn_sub (d.marketRateLp c) (d.marketRateLp b),
      d.marketRateLp_ae_eq hbRep, d.marketRateLp_ae_eq hcRep, hF,
      mulLpTop_ae ν F (δ+A δ), Lp.coeFn_add δ (A δ), hδ,hKernel,
      ae_restrict_mem measurableSet_Ioc] with t hΔ hmb hmc ht hD hA hδt hKt htm
    change Δ t = D (δ+A δ) t
    rw [hΔ,Pi.sub_apply,hmb,hmc,show D (δ+A δ) t = F t * (δ+A δ) t from hD,hA,Pi.add_apply,ht,hδt,
      show A δ t = K.applyFun δ t from hKt,K.applyFun_eq_intervalIntegral δ htm]
    have hν : volume.restrict (Ioc 0 t) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc_right htm.2) le_rfl
    have hInt : (∫ s in 0..t, K.kernel (s,t) * δ s) =
        (b₀ t/f t) * (∫ s in 0..t, d.secantKernel b₀ c₀ s t * (c₀ s-b₀ s)) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le htm.1.le,intervalIntegral.integral_of_le htm.1.le]
      apply integral_congr_ae
      filter_upwards [hδ.filter_mono (ae_mono hν)] with s hst
      change ((b₀ t/f t) * d.secantKernel b₀ c₀ s t) * δ s = _
      rw [hst,mul_assoc]
    rw [hInt, ← d.rateFactor_sub_eq_secant hb hc hbBand hcBand ⟨htm.1.le,htm.2⟩,
      ← he ⟨htm.1.le,htm.2⟩]
    field_simp [(d.mLower_pos.trans_le (hfLower t ⟨htm.1.le,htm.2⟩)).ne']
    ring
  obtain ⟨S,_,hS,hNorm⟩ := K.exists_resolvent d.T_nonneg
  have hEΔ : (1+A) δ = E Δ := by
    rw [hFactor, ← show (E*D) (δ+A δ) = E (D (δ+A δ)) from rfl, hED, one_apply_eq_self]
    rfl
  have hδeq : δ = S (E Δ) := by
    rw [← hEΔ, ← show (S*(1+A)) δ = S ((1+A) δ) from rfl, hS, one_apply_eq_self]
  have hE : ‖E‖ ≤ d.mLower⁻¹ :=
    (norm_mulLpTop_apply_le _ _).trans (norm_positiveInvLpTop_le _ _ d.mLower_pos hF₀)
  change ‖δ‖ ≤ _
  rw [hδeq]
  calc
    _ ≤ ‖S*E‖ * ‖Δ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖S‖ * ‖E‖) * ‖Δ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (Real.exp (K.bound*d.T) * d.mLower⁻¹) * ‖Δ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hNorm hE (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
    _ = _ := by
      rw [mul_comm (Real.exp (K.bound*d.T))]
      congr 3
      change d.bUpper*d.kernelLipschitz/d.mLower*d.T = d.T*d.bUpper*d.kernelLipschitz/d.mLower
      ring

/-- The factor one half of the uniform Hessian budget for the
maturity-rate map on the leverage band. -/
noncomputable def marketRateRemainderBound : ℝ :=
  d.T * (d.kernelLipschitz + d.bUpper * d.factorRemainderBound)

theorem marketRateRemainderBound_nonneg : 0 ≤ d.marketRateRemainderBound :=
  mul_nonneg d.T_nonneg (add_nonneg d.kernelLipschitz_nonneg
    (mul_nonneg d.bUpper_pos.le d.factorRemainderBound_nonneg))

/-- A measurable representative may be changed on a null set so its
pointwise difference from the reference representative is bounded by the
essential supremum of the class difference. -/
theorem exists_leverageRep_sub_le_norm {b c : TimeLinf d.T} {b₀ c₀ : ℝ → ℝ}
    (hb : Measurable b₀) (hc : Measurable c₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper) :
    ∃ c₁ : ℝ → ℝ, Measurable c₁ ∧ (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₁ ∧
      (∀ t ∈ Icc 0 d.T, c₁ t ∈ Icc d.bLower d.bUpper) ∧
      ∀ t ∈ Icc 0 d.T, |c₁ t-b₀ t| ≤ ‖c-b‖ := by
  let ν := d.timeMeasure
  let M := ‖c-b‖
  let A : Set ℝ := {t | |c₀ t-b₀ t| ≤ M}
  let c₁ := A.piecewise c₀ b₀
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (hc.sub hb)) measurable_const
  have hc₁ : Measurable c₁ := hc.piecewise hA hb
  have hc₁Band (t : ℝ) (ht : t ∈ Icc 0 d.T) : c₁ t ∈ Icc d.bLower d.bUpper := by
    by_cases h : t ∈ A
    · simpa only [c₁, piecewise_eq_of_mem _ _ _ h] using hcBand t ht
    · simpa only [c₁, piecewise_eq_of_notMem _ _ _ h] using hbBand t ht
  have hc₁Bound (t : ℝ) (_ : t ∈ Icc 0 d.T) : |c₁ t-b₀ t| ≤ M := by
    by_cases h : t ∈ A
    · change |A.piecewise c₀ b₀ t-b₀ t| ≤ M
      rw [piecewise_eq_of_mem _ _ _ h]
      exact h
    · change |A.piecewise c₀ b₀ t-b₀ t| ≤ M
      rw [piecewise_eq_of_notMem _ _ _ h, sub_self, abs_zero]
      exact norm_nonneg _
  have hδ : ((c-b : TimeLinf d.T) : ℝ → ℝ) =ᵐ[ν] fun t => c₀ t-b₀ t := by
    filter_upwards [Lp.coeFn_sub c b, hbRep, hcRep] with t ht hbt hct
    rw [ht,Pi.sub_apply,hbt,hct]
  have hc₁Rep : (c : ℝ → ℝ) =ᵐ[ν] c₁ := by
    filter_upwards [hcRep,hδ,ae_norm_le_norm_LpTop ν (c-b)] with t hct ht hn
    rw [ht, Real.norm_eq_abs] at hn
    exact hct.trans (piecewise_eq_of_mem _ _ _ (show t ∈ A from hn)).symm
  exact ⟨c₁,hc₁,hc₁Rep,hc₁Band,hc₁Bound⟩

/-- The remainder estimate for the actual Fréchet derivative, in the
norm of essentially bounded market-rate classes. -/
theorem norm_marketRateLp_linear_remainder_le {b c : TimeLinf d.T}
    (hbPos : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ c₀ : ℝ → ℝ} (hb : Measurable b₀) (hc : Measurable c₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper) :
    ‖d.marketRateLp c-d.marketRateLp b-d.jacobianLp b hbPos (c-b)‖ ≤
      d.marketRateRemainderBound * ‖c-b‖^2 := by
  let ν := d.timeMeasure
  let M := ‖c-b‖
  obtain ⟨c₁,hc₁,hc₁Rep,hc₁Band,hc₁Bound⟩ :=
    d.exists_leverageRep_sub_le_norm hb hc hbRep hcRep hbBand hcBand
  have hδ₁ : ((c-b : TimeLinf d.T) : ℝ → ℝ) =ᵐ[ν] fun s => c₁ s-b₀ s := by
    filter_upwards [Lp.coeFn_sub c b,hc₁Rep,hbRep] with s hst h₁ h₂
    rw [hst,Pi.sub_apply,h₁,h₂]
  have hF : ∀ᵐ t ∂ν, ‖(d.marketRateLp c-d.marketRateLp b-d.jacobianLp b hbPos (c-b)) t‖ ≤
      d.marketRateRemainderBound*M^2 := by
    filter_upwards [Lp.coeFn_sub (d.marketRateLp c-d.marketRateLp b) (d.jacobianLp b hbPos (c-b)),
      Lp.coeFn_sub (d.marketRateLp c) (d.marketRateLp b), d.marketRateLp_ae_eq hc₁Rep,
      d.marketRateLp_ae_eq hbRep, d.jacobianLp_ae_eq hbPos hbRep (c-b),
      hδ₁,ae_restrict_mem measurableSet_Ioc] with t hts htD hct hbt hJ hδt ht
    rw [hts,Pi.sub_apply,htD,Pi.sub_apply,hct,hbt,hJ,Real.norm_eq_abs]
    have hν : volume.restrict (Ioc 0 t) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have he : d.linearMarketRate b₀ (c-b : TimeLinf d.T) t =
        d.linearMarketRate b₀ (fun s => c₁ s-b₀ s) t := by
      unfold linearMarketRate
      rw [hδt]
      congr 2
      rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
      apply integral_congr_ae
      filter_upwards [hδ₁.filter_mono (ae_mono hν)] with s hds
      rw [hds]
    rw [he]
    calc
      _ ≤ t*(d.kernelLipschitz+d.bUpper*d.factorRemainderBound)*M^2 :=
        d.abs_marketRate_linear_remainder_le hb hc₁ hbBand hc₁Band hc₁Bound ⟨ht.1.le,ht.2⟩
      _ ≤ _ := by
        unfold marketRateRemainderBound
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ht.2 (add_nonneg d.kernelLipschitz_nonneg
            (mul_nonneg d.bUpper_pos.le d.factorRemainderBound_nonneg))) (sq_nonneg _)
  simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul,M] using
    Lp.norm_le_of_ae_bound (mul_nonneg d.marketRateRemainderBound_nonneg (sq_nonneg M)) hF

/-- The uniform inverse-Jacobian bound for the calibration band. -/
noncomputable def inverseRateBound : ℝ :=
  d.mLower⁻¹ * Real.exp (d.T*d.bUpper*d.kernelLipschitz/d.mLower)

theorem inverseRateBound_nonneg : 0 ≤ d.inverseRateBound :=
  mul_nonneg (inv_nonneg.mpr d.mLower_pos.le) (Real.exp_pos _).le

/-- A calibrated leverage increment has a quadratic remainder after
applying the inverse Jacobian to the observed maturity-rate shock. -/
theorem norm_leverage_linear_remainder_le {b c : TimeLinf d.T}
    (hbPos : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ c₀ : ℝ → ℝ} (hb : Measurable b₀) (hc : Measurable c₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper)
    (J : TimeLinf d.T ≃L[ℝ] TimeLinf d.T)
    (hJ : (J : TimeLinf d.T →L[ℝ] TimeLinf d.T) = d.jacobianLp b hbPos)
    (hJinv : ‖(J.symm : TimeLinf d.T →L[ℝ] TimeLinf d.T)‖ ≤ d.inverseRateBound) :
    ‖c-b-J.symm (d.marketRateLp c-d.marketRateLp b)‖ ≤
      d.inverseRateBound^3 * d.marketRateRemainderBound * ‖d.marketRateLp c-d.marketRateLp b‖^2 := by
  let δ : TimeLinf d.T := c-b
  let Δ : TimeLinf d.T := d.marketRateLp c-d.marketRateLp b
  let R : TimeLinf d.T := Δ-J δ
  have he : δ-J.symm Δ = -J.symm R := by
    simp only [R,map_sub,ContinuousLinearEquiv.symm_apply_apply,neg_sub]
  have hR : ‖R‖ ≤ d.marketRateRemainderBound * ‖δ‖^2 := by
    change ‖Δ - (J : TimeLinf d.T →L[ℝ] TimeLinf d.T) δ‖ ≤ _
    rw [hJ]
    exact d.norm_marketRateLp_linear_remainder_le hbPos hb hc hbRep hcRep hbBand hcBand
  have hδ : ‖δ‖ ≤ d.inverseRateBound * ‖Δ‖ :=
    d.norm_leverage_sub_le_marketRateLp_sub hb hc hbRep hcRep hbBand hcBand
  change ‖δ-J.symm Δ‖ ≤ d.inverseRateBound^3 * d.marketRateRemainderBound * ‖Δ‖^2
  rw [he,norm_neg]
  calc
    _ ≤ ‖(J.symm : TimeLinf d.T →L[ℝ] TimeLinf d.T)‖ * ‖R‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ d.inverseRateBound * (d.marketRateRemainderBound * ‖δ‖^2) :=
      mul_le_mul hJinv hR (norm_nonneg _) d.inverseRateBound_nonneg
    _ ≤ d.inverseRateBound * (d.marketRateRemainderBound * (d.inverseRateBound * ‖Δ‖)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hδ _) d.marketRateRemainderBound_nonneg)
        d.inverseRateBound_nonneg
    _ = _ := by ring

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
