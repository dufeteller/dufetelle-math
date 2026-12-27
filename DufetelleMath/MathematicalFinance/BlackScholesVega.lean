/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! Black–Scholes forward put coordinates with positive vega. -/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The standard normal cumulative distribution function. -/
noncomputable def standardNormalCdf : ℝ → ℝ := cdf (gaussianReal 0 1)

private theorem standardNormalCdf_eq (x : ℝ) :
    standardNormalCdf x = ∫ y in Iic x, gaussianPDFReal 0 1 y := by
  rw [standardNormalCdf,cdf_eq_real,measureReal_def,
    gaussianReal_apply_eq_integral _ (by norm_num)]
  apply ENNReal.toReal_ofReal
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

private theorem standardNormalCdf_hasDerivAt (x : ℝ) :
    HasDerivAt standardNormalCdf (gaussianPDFReal 0 1 x) x := by
  let p := gaussianPDFReal 0 1
  have hpI : Integrable p := integrable_gaussianPDFReal _ _
  have hpC : Continuous p := by
    dsimp only [p]
    rw [gaussianPDFReal_def]
    fun_prop
  have he (y : ℝ) : standardNormalCdf y-standardNormalCdf 0 = ∫ z in 0..y, p z := by
    simp only [standardNormalCdf_eq]
    exact intervalIntegral.integral_Iic_sub_Iic hpI.integrableOn hpI.integrableOn
  have hd : HasDerivAt (fun y => ∫ z in 0..y, p z) (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (hpC.intervalIntegrable _ _)
      hpC.aestronglyMeasurable.stronglyMeasurableAtFilter hpC.continuousAt
  have hf : standardNormalCdf = fun y => (∫ z in 0..y, p z)+standardNormalCdf 0 := by
    funext y
    rw [← he]
    ring
  rw [hf]
  exact hd.add_const _

/-- Undiscounted Black–Scholes put at forward F, strike K and total
standard deviation v. -/
noncomputable def forwardBlackScholesPut (F K v : ℝ) : ℝ :=
  K*standardNormalCdf (Real.log (K/F)/v+v/2)-
    F*standardNormalCdf (Real.log (K/F)/v-v/2)

/-- Express the Black–Scholes density identity in the two CDF
coordinates, with positive total standard deviation. -/
theorem blackScholes_weighted_pdf_identity {F K v : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hv : 0 < v) :
    F*gaussianPDFReal 0 1 (Real.log (K/F)/v-v/2) =
      K*gaussianPDFReal 0 1 (Real.log (K/F)/v+v/2) := by
  have h := Real.exp_log (div_pos hK hF)
  have hArg :
      -(Real.log (K/F)/v-v/2)^2/2 =
        Real.log (K/F)+(-(Real.log (K/F)/v+v/2)^2/2) := by
    field_simp [hv.ne']
    ring
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  rw [hArg,Real.exp_add,h]
  field_simp [hF.ne']

/-- The strike density gives the exact strictly positive sensitivity
with respect to total standard deviation. -/
theorem forwardBlackScholesPut_hasDerivAt {F K v : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hv : 0 < v) :
    HasDerivAt (forwardBlackScholesPut F K)
      (K*gaussianPDFReal 0 1 (Real.log (K/F)/v+v/2)) v := by
  let m := Real.log (K/F)
  have hD : HasDerivAt (fun u => m/u) (-m/v^2) v := by
    convert (hasDerivAt_inv hv.ne').const_mul m using 1
    · funext u
      exact div_eq_mul_inv _ _
    · ring
  have hH : HasDerivAt (fun u : ℝ => u/2) (1/2) v := (hasDerivAt_id v).div_const 2
  have hPlus := HasDerivAt.add hD hH
  have hMinus := HasDerivAt.sub hD hH
  have hp := ((standardNormalCdf_hasDerivAt (m/v+v/2)).comp v hPlus).const_mul K
  have hm := ((standardNormalCdf_hasDerivAt (m/v-v/2)).comp v hMinus).const_mul F
  have h := HasDerivAt.sub hp hm
  convert h using 1
  · rfl
  · change K*gaussianPDFReal 0 1 (m/v+v/2) =
      K*(gaussianPDFReal 0 1 (m/v+v/2)*(-m/v^2+1/2))-
        F*(gaussianPDFReal 0 1 (m/v-v/2)*(-m/v^2-1/2))
    rw [← mul_assoc, ← mul_assoc F,blackScholes_weighted_pdf_identity hF hK hv]
    ring

/-- Undiscounted put prices are strictly increasing with total
standard deviation at positive forwards and strikes. -/
theorem strictMonoOn_forwardBlackScholesPut {F K : ℝ} (hF : 0 < F) (hK : 0 < K) :
    StrictMonoOn (forwardBlackScholesPut F K) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun x hx => (forwardBlackScholesPut_hasDerivAt hF hK hx).continuousAt.continuousWithinAt
  · intro v hv
    have hv' : 0 < v := interior_subset hv
    rw [(forwardBlackScholesPut_hasDerivAt hF hK hv').deriv]
    exact mul_pos hK (gaussianPDFReal_pos _ _ _ one_ne_zero)

/-- The upper boundary of the forward put range is the strike. -/
theorem forwardBlackScholesPut_tendsto_atTop (F K : ℝ) :
    Tendsto (forwardBlackScholesPut F K) atTop (𝓝 K) := by
  unfold forwardBlackScholesPut
  let m := Real.log (K/F)
  have hInv : Tendsto (fun v : ℝ => m/v) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul m
  have hP : Tendsto (fun v : ℝ => v/2) atTop atTop := by
    simpa only [div_eq_mul_inv,mul_comm,id_eq] using
      Tendsto.const_mul_atTop (by norm_num : 0 < (2:ℝ)⁻¹) tendsto_id
  have hM : Tendsto (fun v : ℝ => -(v/2)) atTop atBot := by
    simpa only [neg_one_mul] using Tendsto.const_mul_atTop_of_neg (by norm_num : (-1:ℝ) < 0) hP
  have hPlus := (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hInv.add_atTop hP)
  have hMinus := (tendsto_cdf_atBot (gaussianReal 0 1)).comp (hInv.add_atBot hM)
  simpa only [standardNormalCdf,Function.comp_apply,m,← sub_eq_add_neg,
    mul_one,mul_zero,sub_zero] using (hPlus.const_mul K).sub (hMinus.const_mul F)

/-- The lower boundary of the price range is intrinsic value,
including at the at-the-money forward. -/
theorem forwardBlackScholesPut_tendsto_zero {F K : ℝ} (hF : 0 < F) (hK : 0 < K) :
    Tendsto (forwardBlackScholesPut F K) (𝓝[>] (0:ℝ)) (𝓝 (max (K-F) 0)) := by
  unfold forwardBlackScholesPut
  let m := Real.log (K/F)
  have hId : Tendsto (fun v : ℝ => v) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hP : Tendsto (fun v : ℝ => v/2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_div] using hId.div_const 2
  have hM : Tendsto (fun v : ℝ => -(v/2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using hP.neg
  rcases lt_trichotomy F K with hFK | rfl | hKF
  · have hm : 0 < m := Real.log_pos ((one_lt_div hF).2 hFK)
    have hInv : Tendsto (fun v : ℝ => m/v) (𝓝[>] (0:ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hm tendsto_inv_nhdsGT_zero
    have hPlus := (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hInv.atTop_add hP)
    have hMinus := (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hInv.atTop_add hM)
    simpa only [standardNormalCdf,Function.comp_apply,m,← sub_eq_add_neg,
      mul_one,max_eq_left (sub_nonneg.mpr hFK.le)] using (hPlus.const_mul K).sub (hMinus.const_mul F)
  · have hC := (standardNormalCdf_hasDerivAt 0).continuousAt
    have hl : Tendsto (fun v : ℝ => standardNormalCdf (v/2)) (𝓝[>] (0:ℝ))
        (𝓝 (standardNormalCdf 0)) := hC.tendsto.comp hP
    have hr : Tendsto (fun v : ℝ => standardNormalCdf (-(v/2))) (𝓝[>] (0:ℝ))
        (𝓝 (standardNormalCdf 0)) := hC.tendsto.comp hM
    simpa only [div_self hF.ne',Real.log_one,zero_div,zero_add,zero_sub,
      sub_self,max_self] using (hl.const_mul F).sub (hr.const_mul F)
  · have hm : m < 0 := Real.log_neg (div_pos hK hF) ((div_lt_one hF).2 hKF)
    have hInv : Tendsto (fun v : ℝ => m/v) (𝓝[>] (0:ℝ)) atBot := by
      simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop_of_neg hm tendsto_inv_nhdsGT_zero
    have hPlus := (tendsto_cdf_atBot (gaussianReal 0 1)).comp (hInv.atBot_add hP)
    have hMinus := (tendsto_cdf_atBot (gaussianReal 0 1)).comp (hInv.atBot_add hM)
    simpa only [standardNormalCdf,Function.comp_apply,m,← sub_eq_add_neg,
      mul_zero,sub_zero,max_eq_right (sub_nonpos.mpr hKF.le)] using (hPlus.const_mul K).sub (hMinus.const_mul F)

/-- Each strictly interior put price has a unique finite positive
Black–Scholes total standard deviation. -/
theorem existsUnique_forwardBlackScholesTotalDeviation {F K p : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hp : p ∈ Ioo (max (K-F) 0) K) :
    ∃! v : ℝ, 0 < v ∧ forwardBlackScholesPut F K v = p := by
  have hLow := (forwardBlackScholesPut_tendsto_zero hF hK).eventually_lt_const hp.1
  obtain ⟨a,ha,hPa⟩ := (eventually_mem_nhdsWithin.and hLow).exists
  have ha' : 0 < a := ha
  have hHigh := (forwardBlackScholesPut_tendsto_atTop F K).eventually_const_lt hp.2
  obtain ⟨b,hab,hPb⟩ := ((eventually_gt_atTop a).and hHigh).exists
  have hCont : ContinuousOn (forwardBlackScholesPut F K) (Icc a b) := by
    intro v hv
    exact (forwardBlackScholesPut_hasDerivAt hF hK (ha'.trans_le hv.1)).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hPv⟩ := intermediate_value_Icc hab.le hCont ⟨hPa.le,hPb.le⟩
  have hv' : 0 < v := ha'.trans_le hv.1
  refine ⟨v,⟨hv',hPv⟩,?_⟩
  intro u hu
  exact (strictMonoOn_forwardBlackScholesPut hF hK).injOn hu.1 hv' (hu.2.trans hPv.symm)

/-- The implied standard-deviation coordinate has a differentiable
local inverse at every positive Black–Scholes standard deviation. -/
theorem exists_forwardBlackScholesPut_localInverse {F K v : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hv : 0 < v) :
    let f := forwardBlackScholesPut F K
    let vega := K*gaussianPDFReal 0 1 (Real.log (K/F)/v+v/2)
    0 < vega ∧ ∃ g : ℝ → ℝ,
      HasStrictDerivAt g vega⁻¹ (f v) ∧
      (∀ᶠ u in 𝓝 v, g (f u) = u) ∧
      (∀ᶠ p in 𝓝 (f v), f (g p) = p) := by
  dsimp only
  let d := fun u => K*gaussianPDFReal 0 1 (Real.log (K/F)/u+u/2)
  have hStrict : HasStrictDerivAt (forwardBlackScholesPut F K) (d v) v := by
    apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    · filter_upwards [(isOpen_Ioi.mem_nhds hv : Ioi (0:ℝ) ∈ 𝓝 v)] with u hu
      exact forwardBlackScholesPut_hasDerivAt hF hK hu
    · dsimp only [d]
      simp only [gaussianPDFReal_def]
      fun_prop (disch := exact hv.ne')
  have hVega : 0 < d v := mul_pos hK (gaussianPDFReal_pos _ _ _ one_ne_zero)
  exact ⟨hVega, hStrict.localInverse _ _ _ hVega.ne', hStrict.to_localInverse hVega.ne',
    hStrict.eventually_left_inverse hVega.ne', hStrict.eventually_right_inverse hVega.ne'⟩

/-- The sensitivity per unit implied volatility is the sensitivity
per unit put price multiplied by the Black–Scholes vega at fixed
positive maturity. -/
theorem forwardBlackScholesPut_impliedVol_sensitivity {F K T σ adj : ℝ} {P : ℝ → ℝ}
    (hF : 0 < F) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ)
    (hP : HasDerivAt P adj (forwardBlackScholesPut F K (Real.sqrt T*σ))) :
    HasDerivAt (fun q => P (forwardBlackScholesPut F K (Real.sqrt T*q)))
      (adj*(K*gaussianPDFReal 0 1 (Real.log (K/F)/(Real.sqrt T*σ)+Real.sqrt T*σ/2)*Real.sqrt T)) σ := by
  have hT' := Real.sqrt_pos.mpr hT
  have hσ' : HasDerivAt (fun q : ℝ => Real.sqrt T*q) (Real.sqrt T) σ := by
    convert (hasDerivAt_id σ).const_mul (Real.sqrt T) using 1 <;> simp
  have hBS := forwardBlackScholesPut_hasDerivAt hF hK (mul_pos hT' hσ)
  exact hP.comp σ (hBS.comp σ hσ')

end DufetelleMath.MathematicalFinance
