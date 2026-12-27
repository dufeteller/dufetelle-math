/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Exact complex Gaussian modulus for Heston price interpolation. -/

open Complex MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Completing the real part of a complex square gives a real
Gaussian and the correction depending on the imaginary mean. -/
theorem re_complex_gaussian_square {z α : ℂ} (hα : 0 < α.re) (x : ℝ) :
    (((x:ℂ)-z)^2/α).re =
      α.re/Complex.normSq α*(x-z.re-α.im*z.im/α.re)^2-z.im^2/α.re := by
  have hD : 0 < Complex.normSq α := by
    rw [Complex.normSq_apply]
    nlinarith only [sq_pos_of_pos hα,sq_nonneg α.im]
  rw [Complex.div_re]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_sub]
  rw [Complex.normSq_apply] at hD ⊢
  field_simp [hα.ne',hD.ne']
  ring

/-- The extension of a Gaussian density to a complex volatility
multiplier, on the domain where its real quadratic coefficient
is positive. -/
noncomputable def complexVolatilityGaussianKernel (a z : ℂ) (q x : ℝ) : ℂ :=
  Complex.exp (-((x:ℂ)-z)^2/((2*q:ℝ):ℂ)/a^2)/(a*(Real.sqrt (2*Real.pi*q):ℝ))

/-- The integral of the modulus of the complex Gaussian kernel
is explicit on the interpolation disk. -/
theorem integral_norm_complexVolatilityGaussianKernel {a z : ℂ} {q : ℝ}
    (hq : 0 < q) (ha : 0 < (a^2).re) :
    (∫ x, ‖complexVolatilityGaussianKernel a z q x‖) =
      ‖a‖/Real.sqrt ((a^2).re)*Real.exp (z.im^2/(2*q*(a^2).re)) := by
  let α := a^2
  let B := α.re/(2*q*Complex.normSq α)
  let d := -z.re-α.im*z.im/α.re
  let M := Real.exp (z.im^2/(2*q*α.re))/(‖a‖*Real.sqrt (2*Real.pi*q))
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hD : Complex.normSq α = ‖a‖^4 := by
    rw [← Complex.sq_norm]
    dsimp only [α]
    rw [norm_pow]
    ring
  have hB : 0 < B := by dsimp only [B]; rw [hD]; positivity
  have hPoint (x : ℝ) : ‖complexVolatilityGaussianKernel a z q x‖ =
      M*Real.exp (-B*(x+d)^2) := by
    unfold complexVolatilityGaussianKernel
    rw [norm_div,Complex.norm_exp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have he : (-((x:ℂ)-z)^2/((2*q:ℝ):ℂ)/a^2).re =
        z.im^2/(2*q*α.re)-B*(x+d)^2 := by
      rw [div_right_comm,Complex.div_ofReal_re,neg_div,Complex.neg_re]
      rw [show (a^2) = α from rfl,re_complex_gaussian_square ha x]
      dsimp only [B,d]
      ring
    rw [he,Real.exp_sub,div_eq_mul_inv]
    dsimp only [M]
    simp only [neg_mul,Real.exp_neg,div_eq_mul_inv]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-B*x^2)) d,integral_gaussian]
  have hS : Real.sqrt (Real.pi/B) = ‖a‖^2*Real.sqrt (2*Real.pi*q)/Real.sqrt α.re := by
    have he : Real.pi/B = ‖a‖^4 *(2*Real.pi*q)/α.re := by
      dsimp only [B]
      rw [hD]
      field_simp [ha.ne',hq.ne',(norm_pos_iff.mpr ha₀).ne']
    rw [he,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ ‖a‖^4)]
    rw [show ‖a‖^4 = (‖a‖^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  rw [hS]
  dsimp only [M,α]
  field_simp [(norm_pos_iff.mpr ha₀).ne',(Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi*q)).ne',
    (Real.sqrt_pos.mpr ha).ne']

/-- The real part of the squared volatility multiplier remains
positive across the priced complex disk. -/
theorem complexVolatility_sq_re_lower {a : ℂ} {R : ℝ} (hR : R < 1/2)
    (ha : ‖a-1‖ ≤ R) :
    1-2*R ≤ (a^2).re := by
  have hRe : |a.re-1| ≤ R := by
    simpa only [Complex.sub_re,Complex.one_re] using (Complex.abs_re_le_norm (a-1)).trans ha
  have hIm : |a.im| ≤ R := by
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using (Complex.abs_im_le_norm (a-1)).trans ha
  have hR₀ := (abs_nonneg _).trans hIm
  have hL : 1-R ≤ a.re := by linarith only [(abs_le.mp hRe).1]
  have he : (1-R)^2 ≤ a.re^2 := pow_le_pow_left₀ (by linarith only [hR]) hL 2
  have hi : a.im^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hIm 2
  rw [pow_two,Complex.mul_re,← sq,← sq]
  nlinarith only [he,hi]

/-- The conditional log-spot mean after extending the volatility
multiplier to the complex plane. -/
noncomputable def complexVolatilityGaussianMean (a : ℂ) (ρ Z A : ℝ) : ℂ :=
  a*(ρ*Z:ℝ)-a^2*(A/2:ℝ)

theorem complexVolatilityGaussianMean_im (a : ℂ) (ρ Z A : ℝ) :
    (complexVolatilityGaussianMean a ρ Z A).im = a.im*(ρ*Z-A*a.re) := by
  simp only [complexVolatilityGaussianMean,Complex.sub_im,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re, mul_zero,zero_add,pow_two]
  ring

/-- The pointwise density bound used before averaging over the
factor uses only its integrated value and its stochastic score. -/
theorem integral_norm_complexVolatilityGaussianKernel_le
    {a : ℂ} {R c₀ A : ℝ} (hR : R < 1/2) (ha : ‖a-1‖ ≤ R)
    (hc : 0 < c₀) (hA : 0 < A) (ρ Z : ℝ) :
    (∫ x, ‖complexVolatilityGaussianKernel a
      (complexVolatilityGaussianMean a ρ Z A) (c₀*A) x‖) ≤
      (1+R)/Real.sqrt (1-2*R) *
        Real.exp (R^2/(c₀*(1-2*R))*(ρ^2*Z^2/A+(1+R)^2*A)) := by
  have hR₀ := (norm_nonneg _).trans ha
  have hD : 0 < 1-2*R := by linarith
  have hRe := complexVolatility_sq_re_lower hR ha
  have hRe₀ := hD.trans_le hRe
  rw [integral_norm_complexVolatilityGaussianKernel (mul_pos hc hA) hRe₀]
  have hNorm : ‖a‖ ≤ 1+R := by
    calc
      ‖a‖ = ‖a-1+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖a-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 1+R := by rw [norm_one,add_comm ‖a-1‖ 1]; exact add_le_add_right ha 1
  have hIm : |a.im| ≤ R := by
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using (Complex.abs_im_le_norm (a-1)).trans ha
  have hImSq : a.im^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hIm 2
  have hReSq : a.re^2 ≤ (1+R)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm a).trans hNorm) 2
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
  · exact div_le_div₀ (by positivity) hNorm (Real.sqrt_pos.mpr hD) (Real.sqrt_le_sqrt hRe)
  · rw [complexVolatilityGaussianMean_im,pow_succ',pow_one]
    have hSquare : (ρ*Z-A*a.re)^2 ≤ 2*(ρ^2*Z^2+A^2*(1+R)^2) := by
      have hh := mul_le_mul_of_nonneg_left hReSq (sq_nonneg A)
      nlinarith only [sq_nonneg (ρ*Z+A*a.re), hh]
    have hNum : a.im * (ρ*Z-A*a.re) * (a.im * (ρ*Z-A*a.re)) ≤
        R^2 * (2*(ρ^2*Z^2+A^2*(1+R)^2)) := by
      rw [← sq,mul_pow]
      exact mul_le_mul hImSq hSquare (sq_nonneg _) (sq_nonneg _)
    calc
      _ ≤ (R^2 * (2*(ρ^2*Z^2+A^2*(1+R)^2)))/(2*(c₀*A)*(1-2*R)) :=
        div_le_div₀ (by positivity) hNum (by positivity)
          (mul_le_mul_of_nonneg_left hRe (by positivity))
      _ = _ := by field_simp [hc.ne',hA.ne',hD.ne']

/-- Numerical moment conditions on the entire price bidisk of §31.2. -/
theorem heston_price_bidisk_moment_budget :
    let R : ℝ := 4/25
    let ρ : ℝ := -7/10
    let ℓ := R^2/((1-ρ^2)*(1-2*R))
    3*ℓ*ρ^2 < 1/8 ∧ 3*ℓ*(1+R)^2 < 2-(1/5:ℝ)^2/2 := by
  norm_num

/-- Dyadic score moment budget for the Gaussian concentration estimate
of the published Heston examples. -/
noncomputable def hestonDyadicScoreBound : ℝ :=
  (3:ℝ)^(1/4:ℝ)*(1+Real.sqrt 2)/(1-(Real.sqrt 2)⁻¹)

theorem hestonDyadicScoreBound_bounds : 0 ≤ hestonDyadicScoreBound ∧ hestonDyadicScoreBound ≤ 12 := by
  have hS := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hlo : (7/5:ℝ) ≤ Real.sqrt 2 := by
    nlinarith only [hS,Real.sqrt_nonneg (2:ℝ),sq_nonneg (Real.sqrt 2-7/5)]
  have hhi : Real.sqrt 2 ≤ 3/2 := by
    nlinarith only [hS,Real.sqrt_nonneg (2:ℝ)]
  have hi : (Real.sqrt 2)⁻¹ ≤ 5/7 := by
    rw [← one_div,div_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
    linarith only [hlo]
  have hQuarter : (3:ℝ)^(1/4:ℝ) ≤ 4/3 := by
    have h₀ : (0:ℝ) ≤ (3:ℝ)^(1/4:ℝ) := by positivity
    apply (pow_le_pow_iff_left₀ h₀ (by norm_num) (by norm_num : (4:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  have hD : 0 < 1-(Real.sqrt 2)⁻¹ := by linarith only [hi]
  have hC : 0 ≤ hestonDyadicScoreBound := by unfold hestonDyadicScoreBound; positivity
  have hC' : hestonDyadicScoreBound ≤ 12 := by
    change (3:ℝ)^(1/4:ℝ)*(1+Real.sqrt 2)/(1-(Real.sqrt 2)⁻¹) ≤ 12
    rw [div_le_iff₀ hD]
    have hm := mul_le_mul hQuarter (add_le_add_right hhi 1)
      (by positivity : 0 ≤ 1+Real.sqrt 2) (by norm_num : (0:ℝ) ≤ 4/3)
    linarith only [hm,hi]
  exact ⟨hC,hC'⟩

/-- The Hölder estimate built from the manuscript's dyadic score
constant and the integrated factor moment is strictly below sixteen. -/
theorem heston_price_bidisk_envelope_lt :
    let R : ℝ := 4/25
    let C := (3:ℝ)^(1/4:ℝ)*(1+Real.sqrt 2)/(1-(Real.sqrt 2)⁻¹)
    (11/10:ℝ)*((1+R)^2/(1-2*R))*C^(2/3:ℝ)*Real.exp ((1/25+2*(1/25:ℝ))/3) < 16 := by
  intro R C
  have hC := hestonDyadicScoreBound_bounds.1
  have hC' := hestonDyadicScoreBound_bounds.2
  change 0 ≤ C at hC
  change C ≤ 12 at hC'
  have hCpow : C^(2/3:ℝ) ≤ 21/4 := by
    refine (Real.rpow_le_rpow hC hC' (by norm_num)).trans ?_
    have h₀ : (0:ℝ) ≤ (12:ℝ)^(2/3:ℝ) := by positivity
    apply (pow_le_pow_iff_left₀ h₀ (by norm_num) (by norm_num : (3:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  have hExp : Real.exp ((1/25+2*(1/25:ℝ))/3) ≤ 25/24 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (x := (1/25:ℝ)) (by norm_num) (by norm_num) using 1 <;> norm_num
  have hProd := mul_le_mul hCpow hExp (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 21/4)
  change (11/10:ℝ)*((1+4/25)^2/(1-2*(4/25)))*C^(2/3:ℝ)*
    Real.exp ((1/25+2*(1/25:ℝ))/3) < 16
  linarith only [hProd]

/-- Two Hölder factors suffice for a payoff on one increment, even
when the volatility multiplier has many calendar cells. -/
theorem heston_single_increment_envelope_lt :
    let R : ℝ := 4/25
    (1+R)/Real.sqrt (1-2*R)*Real.sqrt hestonDyadicScoreBound*
      Real.exp ((1/25+2*(1/25:ℝ))/2) < 8 := by
  intro R
  have hB : (1+R)/Real.sqrt (1-2*R) ≤ 3/2 := by
    change (1+4/25)/Real.sqrt (1-2*(4/25:ℝ)) ≤ 3/2
    have hS : 0 < Real.sqrt (1-2*(4/25:ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    have hSq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-2*(4/25))
    rw [div_le_iff₀ hS]
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [hSq]
  have hC : Real.sqrt hestonDyadicScoreBound ≤ 7/2 := by
    refine (Real.sqrt_le_sqrt hestonDyadicScoreBound_bounds.2).trans ?_
    have hSq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    nlinarith only [hSq]
  have hE : Real.exp ((1/25+2*(1/25:ℝ))/2) ≤ 50/47 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (x := (3/50:ℝ)) (by norm_num) (by norm_num) using 1 <;> norm_num
  have hProd := mul_le_mul (mul_le_mul hB hC (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2))
    hE (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2*(7/2))
  linarith only [hProd]

end DufetelleMath.MathematicalFinance
