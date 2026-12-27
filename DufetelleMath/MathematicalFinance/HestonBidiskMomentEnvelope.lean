/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ThreeFactorHolderIntegral
import DufetelleMath.MathematicalFinance.ComplexVolatilityGaussian

/-! The quantitative Heston bidisk envelope from the three stochastic moment bounds. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

noncomputable abbrev hestonBidiskMomentRate : ℝ :=
  (4/25 : ℝ)^2/((1-(-7/10 : ℝ)^2)*(1-2*(4/25 : ℝ)))

/-- The Hölder estimate on the reported Heston bidisk consumes two
self-normalized score moments and one integrated variance moment. -/
theorem lintegral_hestonBidiskPathEnvelope_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A₁ A₂ Z₁ Z₂ : Ω → ℝ} (hA₁ : Measurable A₁) (hA₂ : Measurable A₂)
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ, 0 < A₂ w)
    (hScore₁ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₁ w)^2/(8*A₁ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hScore₂ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₂ w)^2/(8*A₂ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hTime : (∫⁻ w, ENNReal.ofReal (Real.exp
      (3*hestonBidiskMomentRate*(1+4/25)^2*(A₁ w+A₂ w))) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ)))) :
    let ℓ := hestonBidiskMomentRate
    let ρ := (-7/10 : ℝ)
    let R := (4/25 : ℝ)
    ((∫⁻ w, ENNReal.ofReal (Real.exp
      (ℓ*ρ^2*((Z₁ w)^2/A₁ w+(Z₂ w)^2/A₂ w)+ℓ*(1+R)^2*(A₁ w+A₂ w))) ∂μ) *
      ENNReal.ofReal ((11/10 : ℝ)*(1+R)^2/(1-2*R))) < 16 := by
  intro ℓ ρ R
  let f (w : Ω) := ENNReal.ofReal (Real.exp (ℓ*ρ^2*((Z₁ w)^2/A₁ w)))
  let g (w : Ω) := ENNReal.ofReal (Real.exp (ℓ*ρ^2*((Z₂ w)^2/A₂ w)))
  let h (w : Ω) := ENNReal.ofReal (Real.exp (ℓ*(1+R)^2*(A₁ w+A₂ w)))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hh : Measurable h := by dsimp only [h]; fun_prop
  have hCoeff : 3*ℓ*ρ^2 ≤ 1/8 := heston_price_bidisk_moment_budget.1.le
  have hPower (x : ℝ) : (ENNReal.ofReal (Real.exp x))^(3 : ℝ) = ENNReal.ofReal (Real.exp (3*x)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 3) (Real.exp_nonneg _) (by norm_num),← Real.exp_mul]
    exact congrArg (fun y : ℝ => ENNReal.ofReal (Real.exp y)) (mul_comm _ _)
  have hTerm {A Z : Ω → ℝ} (hA : ∀ᵐ w ∂μ, 0 < A w)
      (hZ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z w)^2/(8*A w))) ∂μ) ≤ ENNReal.ofReal hestonDyadicScoreBound) :
      (∫⁻ w, (ENNReal.ofReal (Real.exp (ℓ*ρ^2*((Z w)^2/A w))))^(3 : ℝ) ∂μ) ≤
        ENNReal.ofReal hestonDyadicScoreBound := by
    refine (lintegral_mono_ae ?_).trans hZ
    filter_upwards [hA] with w hw
    rw [hPower]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hPoint := mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ (Z w)^2/A w by positivity)
    exact (by ring : 3*(ℓ*ρ^2*((Z w)^2/A w)) = (3*ℓ*ρ^2)*((Z w)^2/A w)) |>.le.trans
      (hPoint.trans_eq (by ring))
  have hH : (∫⁻ w, h w^(3 : ℝ) ∂μ) ≤ ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))) := by
    simp_rw [h,hPower]
    have he (w : Ω) : 3*(ℓ*(1+R)^2*(A₁ w+A₂ w)) = 3*ℓ*(1+R)^2*(A₁ w+A₂ w) := by ring
    simp_rw [he]
    exact hTime
  have hProduct (w : Ω) : ENNReal.ofReal (Real.exp
      (ℓ*ρ^2*((Z₁ w)^2/A₁ w+(Z₂ w)^2/A₂ w)+ℓ*(1+R)^2*(A₁ w+A₂ w))) = f w*g w*h w := by
    dsimp only [f,g,h]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  have hHolder := lintegral_three_factor_holder (μ := μ) hf hg hh
  have hUpper : (∫⁻ w, f w*g w*h w ∂μ) ≤
      (ENNReal.ofReal hestonDyadicScoreBound)^(1/3 : ℝ)*
      (ENNReal.ofReal hestonDyadicScoreBound)^(1/3 : ℝ)*
      (ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))))^(1/3 : ℝ) := by
    have hF : (∫⁻ w, f w^(3 : ℝ) ∂μ) ≤ ENNReal.ofReal hestonDyadicScoreBound := hTerm hPos₁ hScore₁
    have hG : (∫⁻ w, g w^(3 : ℝ) ∂μ) ≤ ENNReal.ofReal hestonDyadicScoreBound := hTerm hPos₂ hScore₂
    exact hHolder.trans (by gcongr)
  let W := (11/10 : ℝ)*(1+R)^2/(1-2*R)
  have hW : 0 ≤ W := by dsimp only [W,R]; norm_num
  have hC := hestonDyadicScoreBound_bounds.1
  have hIdent : (ENNReal.ofReal hestonDyadicScoreBound)^(1/3 : ℝ)*
      (ENNReal.ofReal hestonDyadicScoreBound)^(1/3 : ℝ)*
      (ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))))^(1/3 : ℝ)*
      ENNReal.ofReal W =
        ENNReal.ofReal (W*hestonDyadicScoreBound^(2/3 : ℝ)*Real.exp (((1/25 : ℝ)+2*(1/25 : ℝ))/3)) := by
    rw [← ENNReal.rpow_add_of_nonneg (1/3) (1/3) (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (0 : ℝ) ≤ 1/3),
      show (1/3 : ℝ)+1/3 = 2/3 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
      ← Real.exp_mul,← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC _) (Real.exp_nonneg _))]
    congr 1
    ring
  simp_rw [hProduct]
  change (∫⁻ w, f w*g w*h w ∂μ)*ENNReal.ofReal W < 16
  have hScaled : (∫⁻ w, f w*g w*h w ∂μ)*ENNReal.ofReal W ≤
      (ENNReal.ofReal hestonDyadicScoreBound)^(1/3 : ℝ)*
      (ENNReal.ofReal hestonDyadicScoreBound)^(1/3 : ℝ)*
      (ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))))^(1/3 : ℝ)*
      ENNReal.ofReal W := by gcongr
  refine (hScaled.trans_eq hIdent).trans_lt ?_
  have hNum : W*hestonDyadicScoreBound^(2/3 : ℝ)*Real.exp (((1/25 : ℝ)+2*(1/25 : ℝ))/3) < 16 := by
    have E := heston_price_bidisk_envelope_lt
    change (11/10 : ℝ)*((1+R)^2/(1-2*R))*hestonDyadicScoreBound^(2/3 : ℝ)*
      Real.exp (((1/25 : ℝ)+2*(1/25 : ℝ))/3) < 16 at E
    simpa only [W,div_eq_mul_inv,mul_assoc] using E
  simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 16)).mpr hNum

end DufetelleMath.MathematicalFinance
