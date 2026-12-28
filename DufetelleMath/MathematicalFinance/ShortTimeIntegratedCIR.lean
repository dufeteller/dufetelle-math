/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRIntegratedVarianceLaplace
import DufetelleMath.MathematicalFinance.ConditionalGaussianMomentBudgets

/-! Small-time budgets for the normalized occupation integral. -/

open Real MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The backward occupation test of the comparison CIR has
nonpositive residual for a nonnegative factor whose drift dominates
the comparison drift and whose diffusion variance is no larger. -/
theorem cirIntegratedVarianceBackwardTest_comparison_residual_le
    {κ θ ξ s R t y A drift halfVariance : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (ht : t ≤ R)
    (hDrift : κ*(θ-y) ≤ drift) (hVar : halfVariance ≤ ξ^2*y/2) :
    let F := cirIntegratedVarianceBackwardTest κ θ ξ s R
    deriv (fun u => F u y A) t+
      drift*deriv (fun z => F t z A) y+
      halfVariance*deriv (fun z => deriv (fun w => F t w A) z) y+
      y*deriv (F t y) A ≤ 0 := by
  let F := cirIntegratedVarianceBackwardTest κ θ ξ s R
  let H := cirIntegratedVarianceLaplaceTest κ θ ξ s (R-t)
  let U := cirIntegratedRiccati κ ξ s (R-t)
  let Z := Real.exp (-s*A)
  have h₁ (z : ℝ) : HasDerivAt (fun w => F t w A) (Z*(-U*H z)) z :=
    ((cirIntegratedVarianceLaplaceTest_backward (θ := θ) (ξ := ξ) hκ hs (R-t) z).1).const_mul Z
  have h₂ : HasDerivAt (fun z => Z*(-U*H z)) (Z*(U^2*H y)) y :=
    ((cirIntegratedVarianceLaplaceTest_backward (θ := θ) (ξ := ξ) hκ hs (R-t) y).2.1).const_mul Z
  have hUy : 0 ≤ U := cirIntegratedRiccati_nonneg (ξ := ξ) hκ hs (sub_nonneg.mpr ht)
  have hHy : 0 ≤ H y := (Real.exp_pos _).le
  have hDy : deriv (fun z => F t z A) y ≤ 0 := by
    rw [(h₁ y).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hUy) hHy)
  have hDyy : 0 ≤ deriv (fun z => deriv (fun w => F t w A) z) y := by
    have he : (fun z => deriv (fun w => F t w A) z) = fun z => Z*(-U*H z) :=
      funext fun z => (h₁ z).deriv
    rw [he,h₂.deriv]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) hHy)
  have hd : drift*deriv (fun z => F t z A) y ≤ κ*(θ-y)*deriv (fun z => F t z A) y :=
    mul_le_mul_of_nonpos_right hDrift hDy
  have hv : halfVariance*deriv (fun z => deriv (fun w => F t w A) z) y ≤
      ξ^2*y/2*deriv (fun z => deriv (fun w => F t w A) z) y :=
    mul_le_mul_of_nonneg_right hVar hDyy
  have h := cirIntegratedVarianceBackwardTest_generator_cancel (θ := θ) (ξ := ξ) hκ hs R t y A
  change deriv (fun u => F u y A) t+κ*(θ-y)*deriv (fun z => F t z A) y+
    ξ^2*y/2*deriv (fun z => deriv (fun w => F t w A) z) y+y*deriv (F t y) A = 0 at h
  change deriv (fun u => F u y A) t+drift*deriv (fun z => F t z A) y+
    halfVariance*deriv (fun z => deriv (fun w => F t w A) z) y+y*deriv (F t y) A ≤ 0
  linarith only [hd,hv,h]

/-- Normalize integrated variance by the square of the cell length.
The large-frequency rate is then independent of the cell length
all the way down to zero. -/
theorem cirIntegratedVariance_scaledLaplace_sqrt_decay {κ θ ξ h T s y : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ)
    (hh : 0 < h) (hT : h ≤ T) (hy : 0 ≤ y)
    (hs : max (κ^2*T^2/(2*ξ^2)) (8/ξ^2) ≤ s) :
    cirIntegratedVarianceLaplaceTest κ θ ξ (s/h^2) h y ≤
      Real.exp (-(κ*θ/(8*ξ))*Real.sqrt s) := by
  have hs₀ : 0 ≤ s := (show 0 ≤ 8/ξ^2 by positivity).trans ((le_max_right _ _).trans hs)
  have hH : 0 < h^2 := by positivity
  have hκL : κ^2/(2*ξ^2) ≤ s/h^2 := by
    apply (le_div_iff₀ hH).2
    calc
      _ = κ^2*h^2/(2*ξ^2) := by ring
      _ ≤ κ^2*T^2/(2*ξ^2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hT 2) (sq_nonneg _)) (by positivity)
      _ ≤ _ := (le_max_left _ _).trans hs
  have hξL : 8/(ξ^2*h^2) ≤ s/h^2 := by
    apply (le_div_iff₀ hH).2
    rw [show 8/(ξ^2*h^2)*h^2 = 8/ξ^2 by field_simp [hh.ne',hξ.ne']]
    exact (le_max_right _ _).trans hs
  have hDecay := cirIntegratedVarianceLaplaceTest_sqrt_decay hκ hθ hξ hh (le_refl h) hy (max_le hκL hξL)
  rw [Real.sqrt_div hs₀,Real.sqrt_sq hh.le,
    show -(κ*θ*h/(8*ξ))*(Real.sqrt s/h) = -(κ*θ/(8*ξ))*Real.sqrt s by
      field_simp [hh.ne',hξ.ne']] at hDecay
  exact hDecay

/-- A comparison with the CIR affine test yields inverse moments of
every order for the h⁻²-normalized occupation integral, uniformly
over the allowed cell lengths and nonnegative starting states. -/
theorem cirIntegratedVariance_scaled_inverse_moment_of_laplace_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → ℝ} (hA : Measurable A) (hPos : ∀ᵐ ω ∂μ, 0 < A ω)
    {κ θ ξ h T y p : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ)
    (hh : 0 < h) (hT : h ≤ T) (hy : 0 ≤ y) (hp : 0 < p)
    (hLap : ∀ s > 0, (∫ ω, Real.exp (-((A ω/h^2)*s)) ∂μ) ≤
      cirIntegratedVarianceLaplaceTest κ θ ξ (s/h^2) h y) :
    let c := κ*θ/(8*ξ)
    let s₀ := max (κ^2*T^2/(2*ξ^2)) (8/ξ^2)
    Integrable (fun ω => (1/(A ω/h^2))^p) μ ∧
      Real.Gamma p * (∫ ω, (1/(A ω/h^2))^p ∂μ) ≤
        Real.exp (c*Real.sqrt s₀)*(c^(-2*p)*2*Real.Gamma (2*p)) := by
  let c := κ*θ/(8*ξ)
  let s₀ := max (κ^2*T^2/(2*ξ^2)) (8/ξ^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hs₀ : 0 ≤ s₀ := (show 0 ≤ 8/ξ^2 by positivity).trans (le_max_right _ _)
  have hLap' (s : ℝ) (hs : 0 < s) :
      (∫ ω, Real.exp (-((A ω/h^2)*s)) ∂μ) ≤
        Real.exp (c*Real.sqrt s₀)*Real.exp (-c*Real.sqrt s) := by
    refine (hLap s hs).trans ?_
    by_cases hS : s₀ ≤ s
    · refine (cirIntegratedVariance_scaledLaplace_sqrt_decay hκ hθ hξ hh hT hy hS).trans ?_
      have he : 1 ≤ Real.exp (c*Real.sqrt s₀) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hc.le (Real.sqrt_nonneg _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Real.exp_pos (-c*Real.sqrt s)).le
    · refine (cirIntegratedVarianceLaplaceTest_le_one hκ hθ.le (by positivity) hh.le hy).trans ?_
      rw [← Real.exp_add,Real.one_le_exp_iff]
      have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge hS)) hc.le
      linarith only [he]
  exact DufetelleMath.Probability.inverse_moment_of_sqrt_laplace_envelope μ (hA.div_const _)
    (hPos.mono fun _ h => div_pos h (sq_pos_of_pos hh)) hp hc hLap'

/-- Near a positive initial factor, an early-exit probability of
order h^(2p) improves the uniform inverse moment at scale h⁻²
to a uniform inverse moment at the physical average scale h⁻¹. -/
theorem inverse_factor_average_of_early_exit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → ℝ} (hA : Measurable A) (hA₀ : ∀ᵐ ω ∂μ, 0 < A ω)
    {h p m B C : ℝ} (hh : 0 < h) (hp : 0 < p) (hm : 0 < m)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {G : Set Ω} (hG : MeasurableSet G)
    (hGood : ∀ᵐ ω ∂μ.restrict G, m ≤ A ω/h)
    (hBad : μ.real Gᶜ ≤ C*h^(2*p))
    (hZ : Integrable (fun ω => (1/(A ω/h^2))^(2*p)) μ)
    (hMoment : (∫ ω, (1/(A ω/h^2))^(2*p) ∂μ) ≤ B) :
    Integrable (fun ω => (1/(A ω/h))^p) μ ∧
      (∫ ω, (1/(A ω/h))^p ∂μ) ≤ (1/m)^p+Real.sqrt B*Real.sqrt C := by
  let X := fun ω => (1/(A ω/h))^p
  let Z := fun ω => (1/(A ω/h^2))^p
  have hZM : Measurable Z :=
    (measurable_const.div (hA.div_const (h^2))).pow_const _
  have hPower (ω : Ω) (ha : 0 < A ω) : (Z ω)^2 = (1/(A ω/h^2))^(2*p) := by
    dsimp only [Z]
    rw [mul_comm 2 p,Real.rpow_mul (show 0 ≤ 1/(A ω/h^2) by positivity),Real.rpow_two]
  have hZ₂ : Integrable (fun ω => (Z ω)^2) μ :=
    hZ.congr (hA₀.mono fun ω hw => (hPower ω hw).symm)
  have hZI := ((memLp_two_iff_integrable_sq hZM.aestronglyMeasurable).2 hZ₂).integrable (by norm_num)
  have hZm : (∫ ω, (Z ω)^2 ∂μ) ≤ B := (integral_congr_ae (hA₀.mono hPower)).le.trans hMoment
  have hScale : X =ᵐ[μ] fun ω => h^(-p)*Z ω := by
    filter_upwards [hA₀] with ω hw
    dsimp only [X,Z]
    rw [Real.rpow_neg hh.le,← Real.inv_rpow hh.le,
      ← Real.mul_rpow (inv_nonneg.mpr hh.le) (by positivity)]
    congr 1
    field_simp [hh.ne',hw.ne']
  have hXI : Integrable X μ := (hZI.const_mul _).congr hScale.symm
  have hGoodI : ∫ ω in G, X ω ∂μ ≤ (1/m)^p := by
    have hBound : ∀ᵐ ω ∂μ.restrict G, X ω ≤ (1/m)^p := by
      filter_upwards [hGood] with ω hw
      exact Real.rpow_le_rpow (one_div_nonneg.mpr (hm.le.trans hw)) (one_div_le_one_div_of_le hm hw) hp.le
    refine (integral_mono_ae hXI.integrableOn (integrable_const _) hBound).trans ?_
    rw [MeasureTheory.integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (by
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (measure_mono (subset_univ G) : μ G ≤ μ univ)))
  let ν := μ.restrict Gᶜ
  have hCauchy := sq_integral_mul_factor_le ν hZM (measurable_const (a := (1:ℝ)))
    (ae_of_all _ fun _ => zero_le_one) (integrable_const 1)
    (by simp only [mul_one]; exact (show Integrable _ (μ.restrict Gᶜ) from hZ₂.integrableOn))
  simp only [mul_one,MeasureTheory.integral_const,smul_eq_mul,ν] at hCauchy
  rw [show (μ.restrict Gᶜ).real univ = μ.real Gᶜ by
    rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def]] at hCauchy
  have hSub : (∫ ω in Gᶜ, (Z ω)^2 ∂μ) ≤ B :=
    (setIntegral_le_integral hZ₂ (ae_of_all _ fun _ => sq_nonneg _)).trans hZm
  have hPow : h^(2*p) = (h^p)^2 := by
    rw [mul_comm 2 p,Real.rpow_mul hh.le,Real.rpow_two]
  have hProd : μ.real Gᶜ*(∫ ω in Gᶜ, (Z ω)^2 ∂μ) ≤ (Real.sqrt B*Real.sqrt C*h^p)^2 := by
    refine (mul_le_mul hBad hSub (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hC (Real.rpow_nonneg hh.le _))).trans_eq ?_
    rw [hPow,mul_pow,mul_pow,Real.sq_sqrt hB,Real.sq_sqrt hC]
    ring
  have hBadI : ∫ ω in Gᶜ, X ω ∂μ ≤ Real.sqrt B*Real.sqrt C := by
    rw [integral_congr_ae (hScale.filter_mono ae_restrict_le),integral_const_mul]
    have hZbad := Real.le_sqrt_of_sq_le (hCauchy.trans hProd)
    rw [Real.sqrt_sq (by positivity)] at hZbad
    refine (mul_le_mul_of_nonneg_left hZbad (Real.rpow_nonneg hh.le _)).trans_eq ?_
    rw [Real.rpow_neg hh.le]
    field_simp [(Real.rpow_pos_of_pos hh p).ne']
  refine ⟨hXI,?_⟩
  change (∫ ω, X ω ∂μ) ≤ _
  rw [← integral_add_compl hG hXI]
  exact add_le_add hGoodI hBadI

end DufetelleMath.MathematicalFinance
