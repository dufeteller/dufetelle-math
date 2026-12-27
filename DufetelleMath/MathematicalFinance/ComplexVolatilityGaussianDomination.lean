/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ComplexVolatilityGaussian

/-! Compact-disk Gaussian domination before averaging against bounded payoffs. -/

open Complex MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- A common coercivity coefficient for the Gaussian majorant on the closed interpolation disk. -/
noncomputable def complexGaussianDiskRate (R q : ℝ) : ℝ :=
  (1-2*R)/(2*q*(1+R)^4)

/-- The compact price disk and a bound on the complex mean give a common Gaussian prefactor. -/
noncomputable def complexGaussianDiskBudget (R q Z : ℝ) : ℝ :=
  let c := 1-2*R
  let D := Z+(1+R)^2*Z/c
  Real.exp (Z^2/(2*q*c)+D^2/(2*q*c))/(Real.sqrt c*Real.sqrt (2*Real.pi*q))

/-- The pointwise modulus is dominated by one integrable real Gaussian
on every closed subdisk with bounded mean and positive real variance. -/
theorem norm_complexVolatilityGaussianKernel_disk_le {a z : ℂ} {R q Z : ℝ}
    (hR : R < 1/2) (ha : ‖a-1‖ ≤ R) (hq : 0 < q) (hZ : ‖z‖ ≤ Z) (x : ℝ) :
    ‖complexVolatilityGaussianKernel a z q x‖ ≤
      complexGaussianDiskBudget R q Z*Real.exp (-(complexGaussianDiskRate R q/2)*x^2) := by
  let c := 1-2*R
  let H := 1+R
  let α := a^2
  let p := α.re/(2*q*Complex.normSq α)
  let d := -z.re-α.im*z.im/α.re
  let D := Z+H^2*Z/c
  let b := complexGaussianDiskRate R q
  have hc : 0 < c := by dsimp only [c]; linarith
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans ha
  have hH : 0 < H := by dsimp only [H]; positivity
  have hZ₀ : 0 ≤ Z := (norm_nonneg _).trans hZ
  have hα : c ≤ α.re := complexVolatility_sq_re_lower hR ha
  have hα₀ : 0 < α.re := hc.trans_le hα
  have haNorm : ‖a‖ ≤ H := by
    calc
      ‖a‖ = ‖a-1+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖a-1‖+‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ H := by rw [norm_one]; change ‖a-1‖+1 ≤ 1+R; linarith only [ha]
  have hαNorm : ‖α‖ ≤ H^2 := by
    change ‖a^2‖ ≤ H^2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg a) haNorm 2
  have hαLo : α.re^2 ≤ Complex.normSq α := by
    rw [Complex.normSq_apply]
    nlinarith only [sq_nonneg α.im]
  have hαHi : Complex.normSq α ≤ H^4 := by
    rw [← Complex.sq_norm,show H^4 = (H^2)^2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg α) hαNorm 2
  have hαSqPos : 0 < Complex.normSq α := (sq_pos_of_pos hα₀).trans_le hαLo
  have hαIm : |α.im| ≤ H^2 := (Complex.abs_im_le_norm α).trans hαNorm
  have hzRe : |z.re| ≤ Z := (Complex.abs_re_le_norm z).trans hZ
  have hzIm : |z.im| ≤ Z := (Complex.abs_im_le_norm z).trans hZ
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hd : |d| ≤ D := by
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_div,abs_of_pos hα₀,abs_mul]
    exact add_le_add hzRe (div_le_div₀ (by positivity)
      (mul_le_mul hαIm hzIm (abs_nonneg _) (sq_nonneg H)) hc hα)
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hpLower : b ≤ p := by
    change c/(2*q*H^4) ≤ α.re/(2*q*Complex.normSq α)
    exact div_le_div₀ hα₀.le hα (by positivity) (mul_le_mul_of_nonneg_left hαHi (by positivity))
  have hpUpper : p ≤ 1/(2*q*c) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*q*c)).mpr
    change α.re/(2*q*Complex.normSq α)*(2*q*c) ≤ 1
    rw [div_mul_eq_mul_div]
    refine (div_le_one (by positivity)).mpr ?_
    have he : α.re*c ≤ Complex.normSq α :=
      (mul_le_mul_of_nonneg_left hα hα₀.le).trans (by simpa only [pow_two] using hαLo)
    calc
      α.re*(2*q*c) = (2*q)*(α.re*c) := by ring
      _ ≤ (2*q)*Complex.normSq α := mul_le_mul_of_nonneg_left he (by positivity)
  have hSqrtA : Real.sqrt c ≤ ‖a‖ := by
    have hcA : c ≤ ‖a‖^2 := by
      rw [← norm_pow]
      exact hα.trans ((le_abs_self α.re).trans (Complex.abs_re_le_norm α))
    exact (Real.sqrt_le_sqrt hcA).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hSquare : x^2/2 ≤ (x+d)^2+d^2 := by nlinarith only [sq_nonneg (x+2*d)]
  have hdSq : d^2 ≤ D^2 := (sq_abs d).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hd 2)
  have hzImSq : z.im^2 ≤ Z^2 := (sq_abs z.im).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hzIm 2)
  have hTail : -(p*(x+d)^2) ≤ -(b/2)*x^2+D^2/(2*q*c) := by
    have h₁ := mul_le_mul_of_nonneg_left hSquare hp₀
    have h₂ : b*x^2 ≤ p*x^2 := mul_le_mul_of_nonneg_right hpLower (sq_nonneg _)
    have h₃ : p*d^2 ≤ (1/(2*q*c))*D^2 :=
      mul_le_mul hpUpper hdSq (sq_nonneg _) (by positivity)
    linarith only [h₁,h₂,h₃,mul_add p ((x+d)^2) (d^2),
      show (1/(2*q*c))*D^2 = D^2/(2*q*c) by ring,
      show p*(x^2/2) = (p*x^2)/2 by ring,
      show (b/2)*x^2 = (b*x^2)/2 by ring]
  have hExpRe : (-((x : ℂ)-z)^2/((2*q : ℝ) : ℂ)/a^2).re =
      z.im^2/(2*q*α.re)-p*(x+d)^2 := by
    rw [div_right_comm,Complex.div_ofReal_re,neg_div,Complex.neg_re]
    rw [show (a^2) = α from rfl,re_complex_gaussian_square hα₀ x]
    dsimp only [p,d]
    ring
  have hExpBd : (-((x : ℂ)-z)^2/((2*q : ℝ) : ℂ)/a^2).re ≤
      Z^2/(2*q*c)+D^2/(2*q*c)-(b/2)*x^2 := by
    have hTop := div_le_div₀ (sq_nonneg _) hzImSq (by positivity : 0 < 2*q*c)
      (mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ 2*q))
    rw [hExpRe]
    linarith only [hTop,hTail]
  unfold complexVolatilityGaussianKernel
  rw [norm_div,Complex.norm_exp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hExpBd) (by positivity)
    (mul_le_mul_of_nonneg_right hSqrtA (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.exp_sub]
  dsimp only [complexGaussianDiskBudget,D,H,c]
  rw [show -(complexGaussianDiskRate R q/2)*x^2 = -(b/2*x^2) by dsimp only [b]; ring,Real.exp_neg]
  ring

/-- The envelope has finite mass with the same radius and variance. -/
theorem integrable_complexGaussianDiskMajorant {R q Z : ℝ}
    (hR₀ : 0 ≤ R) (hR : R < 1/2) (hq : 0 < q) :
    Integrable (fun x : ℝ => complexGaussianDiskBudget R q Z*
      Real.exp (-(complexGaussianDiskRate R q/2)*x^2)) volume := by
  have hB : 0 < complexGaussianDiskRate R q/2 := by
    unfold complexGaussianDiskRate
    have hc : 0 < 1-2*R := by linarith
    positivity
  exact (integrable_exp_neg_mul_sq hB).const_mul _

end DufetelleMath.MathematicalFinance
