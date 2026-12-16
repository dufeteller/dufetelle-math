import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Gaussian bridge and put-generator identities for a terminal smile. -/

open MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

/-- The bridge density identity for independent Gaussian increments
with arbitrary deterministic drifts. -/
theorem terminalSmile_gaussianBridge_density_product
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n x z : ℝ) :
    let v := a+b
    let w := a*b/v
    let center := m + (a/v)*(z-m-n)
    gaussianPDFReal m a.toNNReal x * gaussianPDFReal n b.toNNReal (z-x) =
      gaussianPDFReal (m+n) v.toNNReal z * gaussianPDFReal center w.toNNReal x := by
  intro v w center
  have hv : 0 < v := add_pos ha hb
  have hw : 0 < w := div_pos (mul_pos ha hb) hv
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp only [c]; positivity
  have hNorm : Real.sqrt (c*a)*Real.sqrt (c*b) = Real.sqrt (c*v)*Real.sqrt (c*w) := by
    rw [← Real.sqrt_mul (mul_nonneg hc.le ha.le),← Real.sqrt_mul (mul_nonneg hc.le hv.le)]
    congr 1
    dsimp only [v,w]
    field_simp
  have hExponent : -(x-m)^2/(2*a) + -(z-x-n)^2/(2*b) =
      -(z-(m+n))^2/(2*v) + -(x-center)^2/(2*w) := by
    dsimp only [center,w,v]
    field_simp
    ring
  simp only [gaussianPDFReal,Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ hb.le,
    Real.coe_toNNReal _ hv.le,Real.coe_toNNReal _ hw.le]
  change ((Real.sqrt (c*a))⁻¹*Real.exp (-(x-m)^2/(2*a))) *
      ((Real.sqrt (c*b))⁻¹*Real.exp (-(z-x-n)^2/(2*b))) =
    ((Real.sqrt (c*v))⁻¹*Real.exp (-(z-(m+n))^2/(2*v))) *
      ((Real.sqrt (c*w))⁻¹*Real.exp (-(x-center)^2/(2*w)))
  calc
    _ = (Real.sqrt (c*a)*Real.sqrt (c*b))⁻¹ *
        (Real.exp (-(x-m)^2/(2*a))*Real.exp (-(z-x-n)^2/(2*b))) := by rw [mul_inv]; ring
    _ = (Real.sqrt (c*v)*Real.sqrt (c*w))⁻¹ *
        (Real.exp (-(z-(m+n))^2/(2*v))*Real.exp (-(x-center)^2/(2*w))) := by
      rw [hNorm,← Real.exp_add,hExponent,Real.exp_add]
    _ = _ := by rw [mul_inv]; ring

/-- The log-price drift cancels from the conditional bridge mean in the
constant-variance normalized terminal smile. -/
theorem terminalSmile_logPrice_bridge_density_product
    {a t T : ℝ} (ha : 0 < a) (ht : 0 < t) (htT : t < T) (x z : ℝ) :
    gaussianPDFReal (-(a*t)/2) (a*t).toNNReal x *
      gaussianPDFReal (-(a*(T-t))/2) (a*(T-t)).toNNReal (z-x) =
      gaussianPDFReal (-(a*T)/2) (a*T).toNNReal z *
        gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x := by
  have hT := ht.trans htT
  have h := terminalSmile_gaussianBridge_density_product (mul_pos ha ht)
    (mul_pos ha (sub_pos.mpr htT)) (-(a*t)/2) (-(a*(T-t))/2) x z
  dsimp only at h
  have hv : a*t+a*(T-t) = a*T := by ring
  have hMean : -(a*t)/2 + -(a*(T-t))/2 = -(a*T)/2 := by ring
  have hW : a*t * (a*(T-t))/(a*T) = a*t*(T-t)/T := by field_simp
  have hCenter : -(a*t)/2+(a*t/(a*T))*(z- -(a*t)/2- -(a*(T-t))/2) = t/T*z := by
    field_simp
    ring
  rwa [hv,hMean,hW,hCenter] at h

/-- The logarithmic put source satisfies the distributional identity
\((\partial_{xx}-\partial_x)H=A\delta_{\log(A/B)}\). The test integral
uses the transposed derivative \(\varphi''+\varphi'\). -/
theorem terminalSmile_put_generator_test
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hSupp : HasCompactSupport φ) :
    (∫ x, max 0 (A-B*Real.exp x)*(deriv (deriv φ) x+deriv φ x)) =
      A*φ (Real.log (A/B)) := by
  let z := Real.log (A/B)
  let H := fun x => A-B*Real.exp x
  let U := fun x => H x*deriv φ x+A*φ x
  have hAt : Real.exp z = A/B := Real.exp_log (div_pos hA hB)
  have hHz : H z = 0 := by
    dsimp only [H]
    rw [hAt,mul_div_cancel₀ _ hB.ne',sub_self]
  have hH (x : ℝ) : HasDerivAt H (-B*Real.exp x) x := by
    have h := (hasDerivAt_const x A).sub ((Real.hasDerivAt_exp x).const_mul B)
    convert h using 1
    rw [zero_sub,neg_mul]
  have hφd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hHs : ContDiff ℝ 1 H := contDiff_const.sub (contDiff_const.mul Real.contDiff_exp)
  have hφs : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hU : ContDiff ℝ 1 U := (hHs.mul hφd).add (contDiff_const.mul hφs)
  have hUs : HasCompactSupport U := by
    have h₁ : HasCompactSupport (H * deriv φ) := hSupp.deriv.mul_left
    have h₂ : HasCompactSupport ((fun _ : ℝ => A)*φ) := hSupp.mul_left
    exact h₁.add h₂
  have hD (x : ℝ) : deriv U x = H x*(deriv (deriv φ) x+deriv φ x) := by
    have h₁ := ((hφ.differentiable (by norm_num)) x).hasDerivAt
    have h₂ := ((hφd.differentiable (by norm_num)) x).hasDerivAt
    have hd : HasDerivAt U (-B*Real.exp x*deriv φ x + H x*deriv (deriv φ) x + A*deriv φ x) x :=
      ((hH x).mul h₂).add (h₁.const_mul A)
    rw [hd.deriv]
    dsimp only [H]
    ring
  have hRep (x : ℝ) : max 0 (A-B*Real.exp x)*(deriv (deriv φ) x+deriv φ x) =
      (Iic z).indicator (deriv U) x := by
    by_cases hx : x ≤ z
    · rw [indicator_of_mem (show x ∈ Iic z from hx),hD]
      change max 0 (H x)*_ = _
      rw [max_eq_right]
      have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hB.le
      rw [hAt,mul_div_cancel₀ _ hB.ne'] at h
      exact sub_nonneg.mpr h
    · rw [indicator_of_notMem (show x ∉ Iic z from hx)]
      have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_not_ge hx)) hB.le
      rw [hAt,mul_div_cancel₀ _ hB.ne'] at h
      rw [max_eq_left (sub_nonpos.mpr h),zero_mul]
  simp_rw [hRep]
  rw [integral_indicator measurableSet_Iic,hUs.integral_Iic_deriv_eq hU]
  simp only [U,hHz,zero_mul,zero_add,z]

/-- The Gaussian Duhamel integral is exactly the bridge integral
multiplied by the terminal transition density, including when the
window ends at the fixing. -/
theorem terminalSmile_duhamel_kernel_eq_bridge
    {a s b T : ℝ} (ha : 0 < a) (hs : 0 < s) (hsb : s ≤ b) (hbT : b ≤ T)
    (f : ℝ → ℝ → ℝ) (z : ℝ) :
    let p := fun t => gaussianPDFReal (-(a*t)/2) (a*t).toNNReal
    (∫ t in s..b, ∫ x, f t x * (p t x * p (T-t) (z-x))) =
      p T z * ∫ t in s..b, ∫ x,
        f t x * gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x := by
  intro p
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hsb] at ht
  have ht₀ := hs.trans_le ht.1
  have htT := ht.2.trans hbT
  change (∫ x, f t x * (p t x * p (T-t) (z-x))) =
    p T z * ∫ x, f t x * gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases he : t = T
    · subst t
      simp [p]
    · have h := terminalSmile_logPrice_bridge_density_product ha ht₀ (lt_of_le_of_ne htT he) x z
      change p t x * p (T-t) (z-x) = p T z *
        gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x at h
      change f t x * (p t x * p (T-t) (z-x)) =
        p T z * (f t x * gaussianPDFReal (t/T*z) (a*t*(T-t)/T).toNNReal x)
      rw [h]
      ring

end DufetelleMath.MathematicalFinance
