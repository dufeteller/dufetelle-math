/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GammaPowerMoments
import Foundations.Probability.CenteredFourthExpansion

/-! Exact moments of the mean-one gamma factor of shape 12. -/

open MeasureTheory ProbabilityTheory DufetelleMath.Probability
open scoped ENNReal ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

private theorem integral_gammaMeasure_shape12_pow (n : ℕ) :
    (∫ x, x ^ n ∂gammaMeasure 12 12) = (Real.Gamma (12+(n : ℝ)) / (Real.Gamma 12 * 12 ^ n)) := by
  simpa only [Real.rpow_natCast] using
    (integral_gammaMeasure_rpow (a := 12) (r := 12) (t := n) (by norm_num) (by norm_num) (by positivity))

/-- Inverse fourth budget of the mean-one stationary gamma example. -/
theorem inverseFourthMoment_gamma_shape12 :
    (∫ x, ((x : ℝ)^4)⁻¹ ∂gammaMeasure 12 12) = (12 : ℝ)^4 / (11*10*9*8) := by
  have h := integral_gammaMeasure_rpow (a := 12) (r := 12) (t := -4) (by norm_num) (by norm_num) (by norm_num)
  have he (x : ℝ) : x ^ (-4 : ℝ) = (x^4)⁻¹ := by
    rw [show (-4 : ℝ) = (↑(-(4 : ℤ)) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    norm_num
  simp_rw [he] at h
  rw [h]
  norm_num [show (12 : ℝ)+(-4) = (7 : ℕ)+1 by norm_num,
    show (12 : ℝ) = (11 : ℕ)+1 by norm_num, Real.Gamma_nat_eq_factorial]

private theorem integrable_gammaMeasure_shape12_pow (n : ℕ) :
    Integrable (fun x => x ^ n) (gammaMeasure 12 12) := by
  simpa only [Real.rpow_natCast] using
    (integrable_gammaMeasure_rpow (a := 12) (r := 12) (t := n) (by norm_num) (by norm_num) (by positivity))

/-- Exact centered fourth moment of the mean-one gamma law of shape 12. -/
theorem centeredFourthMoment_gamma_shape12 :
    (∫ x, (x-1)^4 ∂gammaMeasure 12 12) = 3/(12:ℝ)^2 + 6/(12:ℝ)^3 := by
  let _ : IsProbabilityMeasure (gammaMeasure 12 12) := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have h4 := integrable_gammaMeasure_shape12_pow 4
  have h3 := integrable_gammaMeasure_shape12_pow 3
  have h2 := integrable_gammaMeasure_shape12_pow 2
  have h1 : Integrable (fun x => x) (gammaMeasure 12 12) := by
    simpa only [pow_one] using integrable_gammaMeasure_shape12_pow 1
  have hΓ (n : ℕ) : Real.Gamma (12+(n:ℝ)) = ((11+n).factorial : ℝ) := by
    rw [show (12+(n:ℝ)) = ((11+n : ℕ) : ℝ)+1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hΓ₀ : Real.Gamma 12 = (Nat.factorial 11 : ℝ) := by
    have h := hΓ 0
    simp only [Nat.cast_zero, add_zero] at h
    exact h
  have hmean : (∫ x, x ∂gammaMeasure 12 12) = 1 := by
    have h := integral_gammaMeasure_shape12_pow 1
    rw [hΓ 1, hΓ₀] at h
    norm_num [Nat.factorial] at h
    exact h
  rw [DufetelleMath.Probability.integral_sub_one_pow_four h1 h2 h3 h4 hmean,
    integral_gammaMeasure_shape12_pow 4, integral_gammaMeasure_shape12_pow 3,
    integral_gammaMeasure_shape12_pow 2, hΓ 4, hΓ 3, hΓ 2, hΓ₀]
  norm_num [Nat.factorial]

end DufetelleMath.MathematicalFinance
