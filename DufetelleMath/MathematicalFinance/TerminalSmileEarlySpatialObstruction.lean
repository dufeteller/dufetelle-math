/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! A compactly supported spatial obstruction to bounded inversion
when the terminal smile window ends before the fixing. -/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Interval NNReal

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- Derivatives of one-dimensional Gaussian bridge densities admit a
bound inversely proportional to the bridge variance, uniformly in
the centre and the spatial coordinate. -/
theorem terminalSmile_gaussianPDFReal_deriv_abs_le
    (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    |deriv (gaussianPDFReal m v) x| ≤ 1/(Real.sqrt (2*Real.pi)*(v:ℝ)) := by
  let r := (v:ℝ)
  have hr : 0 < r := hv
  let c := Real.sqrt (2*Real.pi*r)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hInner : HasDerivAt (fun z : ℝ => -((z-m)^2)/(2*r)) (-(x-m)/r) x := by
    have h := ((((hasDerivAt_id x).sub_const m).fun_pow 2).neg).div_const (2*r)
    convert h using 1
    norm_num
    field_simp
    simp [id_eq,mul_comm]
  have hD : HasDerivAt (gaussianPDFReal m v) (c⁻¹*(Real.exp (-((x-m)^2)/(2*r))*(-(x-m)/r))) x :=
    hInner.exp.const_mul _
  rw [hD.deriv,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hc),abs_of_pos (Real.exp_pos _),abs_div,
    abs_neg,abs_of_pos hr]
  let u := |x-m|/Real.sqrt r
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hs.le
  have huSq : u^2 = (x-m)^2/r := by
    dsimp only [u]
    rw [div_pow,sq_abs,Real.sq_sqrt hr.le]
  have hSmall : u*Real.exp (-(u^2/2)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_one (Real.exp_pos _)).2
    nlinarith only [sq_nonneg (u-1),Real.add_one_le_exp (u^2/2)]
  have hScale : c = Real.sqrt (2*Real.pi)*Real.sqrt r := by
    dsimp only [c]
    rw [Real.sqrt_mul (by positivity)]
  have hNum : |x-m| = u*Real.sqrt r := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ hs.ne']
  rw [hNum,hScale,show -((x-m)^2)/(2*r) = -(u^2/2) by rw [huSq]; ring]
  calc
    _ = (u*Real.exp (-(u^2/2)))/(Real.sqrt (2*Real.pi)*r) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hSmall (by positivity)

/-- A compactly supported oscillatory primitive with amplitude of
order \(1/N\). Its derivative remains equal to one at the chosen
interior point. -/
noncomputable def terminalSmileSpatialPrimitive (χ : ℝ → ℝ) (c N : ℝ) (x : ℝ) : ℝ :=
  χ x * Real.sin (N*(x-c))/N

theorem terminalSmileSpatialPrimitive_properties
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupport : HasCompactSupport χ)
    {c N : ℝ} (hc : χ c = 1) (hN : 0 < N) :
    let ψ := terminalSmileSpatialPrimitive χ c N
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ HasCompactSupport (deriv ψ) ∧
      deriv ψ c = 1 := by
  intro ψ
  have hSin : ContDiff ℝ ∞ (fun x => Real.sin (N*(x-c))) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hSmooth : ContDiff ℝ ∞ ψ := (hχ.mul hSin).div_const N
  have hSupport' : HasCompactSupport ψ := by
    have he : ψ = χ * (fun x => Real.sin (N*(x-c))/N) := by
      funext x
      simp only [ψ,terminalSmileSpatialPrimitive,Pi.mul_apply,mul_div_assoc]
    rw [he]
    exact hSupport.mul_right
  have hTail : HasDerivAt (fun x => Real.sin (N*(x-c))) N c := by
    have h := (((hasDerivAt_id c).sub_const c).const_mul N).sin
    simpa only [id_eq,sub_self,mul_zero,Real.cos_zero,mul_one,one_mul] using h
  have hDeriv : HasDerivAt ψ 1 c := by
    have h := (((hχ.differentiable (by simp)) c).hasDerivAt.mul hTail).div_const N
    change HasDerivAt (fun x => χ x * Real.sin (N*(x-c))/N) 1 c
    convert h using 1
    simp [hc,hN.ne']
  exact ⟨hSmooth,hSupport',hSupport'.deriv,hDeriv.deriv⟩

/-- Integration by parts bounds the response to the oscillatory
direction by the derivative of the kernel and \(1/N\), despite the
direction's unit value at the interior point. -/
theorem terminalSmileSpatial_response_le
    {χ K : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ)
    {c N C : ℝ} (hc : χ c = 1) (hN : 0 < N) (hC : 0 ≤ C)
    (hK : ContDiff ℝ 1 K)
    (hBound : ∀ x ∈ Function.support χ, |deriv K x| ≤ C) :
    |∫ x, deriv (terminalSmileSpatialPrimitive χ c N) x*K x| ≤
      C * (∫ x, |χ x|)/N := by
  let ψ := terminalSmileSpatialPrimitive χ c N
  obtain ⟨hψ,hψs,hDψs,_⟩ := terminalSmileSpatialPrimitive_properties hχ hSupp hc hN
  have hψD : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hKD : Continuous (deriv K) := hK.continuous_deriv_one
  have h₀ : Integrable (K*ψ) :=
    (hK.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left
  have h₁ : Integrable (K*deriv ψ) :=
    (hK.continuous.mul hψD).integrable_of_hasCompactSupport hDψs.mul_left
  have h₂ : Integrable (deriv K*ψ) :=
    (hKD.mul hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left
  have hParts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := K) (v := ψ)
    (fun x _ => ((hK.differentiable (by norm_num)) x).hasDerivAt)
    (fun x _ => ((hψ.differentiable (by simp)) x).hasDerivAt) h₁ h₂ h₀
  change |∫ x, deriv ψ x*K x| ≤ _
  simp_rw [mul_comm (deriv ψ _) (K _)]
  rw [hParts,abs_neg]
  have hχI : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hSupp
  calc
    _ ≤ ∫ x, |deriv K x*ψ x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume) (fun x => deriv K x*ψ x))
    _ ≤ ∫ x, C*(|χ x|/N) := by
      apply integral_mono_ae h₂.abs ((hχI.abs.div_const N).const_mul C)
      exact ae_of_all _ fun x => by
        change |deriv K x*ψ x| ≤ C*(|χ x|/N)
        by_cases hx : x ∈ Function.support χ
        · have hψx : |ψ x| ≤ |χ x|/N := by
            simp only [ψ,terminalSmileSpatialPrimitive,abs_div,abs_mul,abs_of_pos hN]
            exact div_le_div_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)) hN.le
          rw [abs_mul]
          exact mul_le_mul (hBound x hx) hψx (abs_nonneg _) hC
        · have hx' : χ x = 0 := Function.notMem_support.mp hx
          simp [ψ,terminalSmileSpatialPrimitive,hx']
    _ = _ := by rw [integral_const_mul,integral_div]; ring

/-- The normalized response to a time-independent spatial direction in
the constant-variance bridge formula. -/
noncomputable def terminalSmileSpatialResponse (a s b T : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ t in s..b, ∫ x, f x * gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x

/-- A spatial direction with unit size at the chosen interior point has
a normalized response of order \(1/N\), uniformly in the strike, when
the window ends strictly before the fixing. -/
theorem terminalSmile_earlySpatial_response_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ)
    {c N a s b T : ℝ} (hc : χ c = 1) (hN : 0 < N) (ha : 0 < a)
    (hs : 0 < s) (hsb : s ≤ b) (hbT : b < T) (z : ℝ) :
    let f := deriv (terminalSmileSpatialPrimitive χ c N)
    let D := 1/(Real.sqrt (2*Real.pi)*(a*s*(T-b)/T))
    |terminalSmileSpatialResponse a s b T f z| ≤ (b-s)*(D*(∫ x, |χ x|)/N) := by
  intro f D
  have hT := (hs.trans_le hsb).trans hbT
  let R := fun t => ∫ x, f x * gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x
  let U := D * (∫ x, |χ x|) / N
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hR (t : ℝ) (ht : t ∈ Icc s b) : |R t| ≤ U := by
    let v := a*t*(T-t)/T
    let K := gaussianPDFReal (t/T*z) v.toNNReal
    have hv : 0 < v := by
      have := hs.trans_le ht.1
      have := sub_pos.mpr (ht.2.trans_lt hbT)
      dsimp only [v]
      positivity
    have ht₀ : 0 < t := hs.trans_le ht.1
    have hvL : a*s*(T-b)/T ≤ v := by
      dsimp only [v]
      apply div_le_div_of_nonneg_right _ hT.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht.1 ha.le)
        (sub_le_sub_left ht.2 _) (sub_nonneg.mpr hbT.le) (mul_nonneg ha.le ht₀.le)
    have hK : ContDiff ℝ 1 K := by
      unfold K gaussianPDFReal
      exact contDiff_const.mul (Real.contDiff_exp.comp
        (((contDiff_id.sub contDiff_const).pow 2).neg.div_const _))
    apply terminalSmileSpatial_response_le hχ hSupp hc hN hDpos.le hK
    intro x _
    have hv' : 0 < v.toNNReal := by
      exact_mod_cast (show (0 : ℝ) < (v.toNNReal : ℝ) by simpa only [Real.coe_toNNReal _ hv.le] using hv)
    refine (terminalSmile_gaussianPDFReal_deriv_abs_le (t/T*z) x hv').trans ?_
    rw [Real.coe_toNNReal _ hv.le]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hvL (by positivity))
  obtain ⟨hψ,_,_,_⟩ := terminalSmileSpatialPrimitive_properties hχ hSupp hc hN
  have hm : Measurable R := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    change Measurable (fun p : ℝ × ℝ =>
      f p.2 * gaussianPDFReal (p.1/T*z) (a*p.1*(T-p.1)/T).toNNReal p.2)
    have hM : Measurable (fun p : ℝ × ℝ => p.1/T*z) := by fun_prop
    have hV : Measurable (fun p : ℝ × ℝ => (a*p.1*(T-p.1)/T).toNNReal) :=
      measurable_real_toNNReal.comp (by fun_prop)
    exact (hψ.continuous_deriv (by simp)).measurable.comp measurable_snd |>.mul
      (measurable_uncurry_gaussianPDFReal.comp (hM.prodMk (hV.prodMk measurable_snd)))
  have hI : IntervalIntegrable R volume s b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hsb).2
    apply Integrable.of_bound hm.aestronglyMeasurable U
    exact Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hR t ⟨ht.1.le,ht.2⟩)
  change |∫ t in s..b, R t| ≤ (b-s)*U
  calc
    _ ≤ ∫ t in s..b, |R t| := intervalIntegral.abs_integral_le_integral_abs hsb
    _ ≤ ∫ _ in s..b, U :=
      intervalIntegral.integral_mono_on hsb hI.abs intervalIntegrable_const hR
    _ = _ := by simp [smul_eq_mul]

/-- No uniform inverse estimate can bound an interior point of a
compactly supported spatial direction by its response on any strike
set when the window ends before the fixing. -/
theorem terminalSmile_earlySpatial_no_bounded_inverse
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ)
    {c a s b T : ℝ} (hc : χ c = 1) (ha : 0 < a)
    (hs : 0 < s) (hsb : s ≤ b) (hbT : b < T) {L : ℝ} (hL : 0 ≤ L) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f c = 1 ∧
      ∀ z, L * |terminalSmileSpatialResponse a s b T f z| < 1 := by
  let D := 1/(Real.sqrt (2*Real.pi)*(a*s*(T-b)/T))
  let A := L*(b-s)*D*(∫ x, |χ x|)
  let N := A+1
  have hT := (hs.trans_le hsb).trans hbT
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hχNorm : 0 ≤ ∫ x, |χ x| := integral_nonneg fun _ => abs_nonneg _
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hL (sub_nonneg.mpr hsb)) hD) hχNorm
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨hψ,_,hSuppD,hCenter⟩ := terminalSmileSpatialPrimitive_properties hχ hSupp hc hN
  let f := deriv (terminalSmileSpatialPrimitive χ c N)
  refine ⟨f,(contDiff_infty_iff_deriv.1 hψ).2,hSuppD,hCenter,fun z => ?_⟩
  calc
    _ ≤ L*((b-s)*(D*(∫ x, |χ x|)/N)) :=
      mul_le_mul_of_nonneg_left (terminalSmile_earlySpatial_response_le hχ hSupp hc hN ha hs hsb hbT z) hL
    _ = A/N := by dsimp only [A]; ring
    _ < 1 := (div_lt_one hN).2 (by dsimp only [N]; linarith)

end DufetelleMath.MathematicalFinance
