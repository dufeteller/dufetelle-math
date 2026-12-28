/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRIntegratedVarianceLaplace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Initial-state damping in the short-maturity Heston Fourier transform. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- At one half-life or more, the exact integrated CIR coefficient is at
least the Laplace parameter divided by twice the Riccati rate. -/
theorem cirIntegratedRiccati_half_life_lower {κ ξ s h : ℝ} (hκ : 0 < κ)
    (hs : 0 ≤ s) (hTime : Real.log 2 ≤ cirIntegratedRiccatiRate κ ξ s*h) :
    s/(2*cirIntegratedRiccatiRate κ ξ s) ≤ cirIntegratedRiccati κ ξ s h := by
  let d := cirIntegratedRiccatiRate κ ξ s
  let E := Real.exp (-d*h)
  let D := (κ+d)+(d-κ)*E
  have hd : κ ≤ d := by
    calc
      κ = Real.sqrt (κ^2) := (Real.sqrt_sq hκ.le).symm
      _ ≤ d := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hE : E ≤ 1/2 := by
    have hexp : 2 ≤ Real.exp (d*h) := by
      calc
        2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hTime
    dsimp only [E]
    rw [show -d*h = -(d*h) by ring,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 hexp
  have hD₀ : 0 < D := cirIntegratedRiccati_den_pos hκ hs
  have hD : D ≤ 2*d := by
    have he := mul_le_mul_of_nonneg_left (hE.trans (by norm_num : (1:ℝ)/2 ≤ 1))
      (sub_nonneg.mpr hd)
    dsimp only [D]
    linarith only [he]
  change s/(2*d) ≤ 2*s*(1-E)/D
  have hn : s ≤ 2*s*(1-E) := by nlinarith only [mul_le_mul_of_nonneg_left hE hs]
  exact div_le_div₀ (hs.trans hn) hn hD₀ hD

/-- The affine initial-state factor contributes additional exponential
damping proportional to the Fourier frequency. -/
theorem cirIntegratedRiccati_fourier_lower {κ ξ c a u h : ℝ} (hκ : 0 < κ)
    (hξ : 0 < ξ) (hc : 0 < c) (ha : 0 < a) (hh : 0 ≤ h)
    (hSpeed : κ ≤ ξ*a*Real.sqrt c*|u|)
    (hTime : Real.log 2 ≤ ξ*a*Real.sqrt c*|u| * h) :
    c*a^2*|u|/(8*(ξ*a*Real.sqrt c)) ≤
      cirIntegratedRiccati κ ξ (c*a^2*u^2/2) h := by
  let d₀ := ξ*a*Real.sqrt c
  let s := c*a^2*u^2/2
  let d := cirIntegratedRiccatiRate κ ξ s
  have hS : 0 ≤ s := by dsimp only [s]; positivity
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
  have hu : 0 < |u| := by
    have h := hκ.trans_le hSpeed
    exact pos_of_mul_pos_right h hd₀.le
  have he : (d₀*|u|)^2 = 2*ξ^2*s := by
    dsimp only [d₀,s]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hc.le,sq_abs]
    ring
  have hd : d^2 = κ^2+2*ξ^2*s := Real.sq_sqrt (by positivity)
  have hdNN : 0 ≤ d := Real.sqrt_nonneg _
  have hdown : d₀*|u| ≤ d := by
    apply nonneg_le_nonneg_of_sq_le_sq hdNN
    nlinarith only [he,hd,sq_nonneg κ]
  have hdPos : 0 < d := (mul_pos hd₀ hu).trans_le hdown
  have hUp : d ≤ 2*(d₀*|u|) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have hκsq := pow_le_pow_left₀ hκ.le hSpeed 2
    change κ^2 ≤ (d₀*|u|)^2 at hκsq
    nlinarith only [hd,he,hκsq,sq_nonneg (d₀*|u|)]
  have hCoeff : s/(2*d) ≤ cirIntegratedRiccati κ ξ s h :=
    cirIntegratedRiccati_half_life_lower hκ hS
      (hTime.trans (mul_le_mul_of_nonneg_right hdown hh))
  refine le_trans ?_ hCoeff
  change c*a^2*|u|/(8*d₀) ≤ s/(2*d)
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_left hS (mul_pos zero_lt_two hdPos)
    (mul_le_mul_of_nonneg_left hUp (by norm_num)))
  dsimp only [s]
  field_simp [hd₀.ne',hu.ne']
  nlinarith only [sq_abs u]

end DufetelleMath.MathematicalFinance
