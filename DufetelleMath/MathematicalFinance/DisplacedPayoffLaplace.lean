/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Exact transforms of the payoff factors on the damped real frequency line. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The negative-half-line indicator has transform `-1 / z` at any
complex parameter with strictly negative real part. -/
theorem negativeDigital_laplaceTransform {z : ℂ} (hz : z.re < 0) :
    (∫ x in Iio (0 : ℝ), Complex.exp (-z * (x : ℂ))) = -1 / z := by
  rw [← integral_Iic_eq_integral_Iio,
    integral_exp_mul_complex_Iic (show 0 < (-z).re by simpa), Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, div_neg, neg_div]

/-- The displaced put, with log-strike `l` and positive-part scale `w`,
has the rational transform used in the real affine oracle. -/
theorem displacedPut_laplaceTransform {z : ℂ} (hz : z.re < 0) (l : ℝ) (w : ℂ) :
    (∫ x in Iio l, w * (1 - (Real.exp (x - l) : ℂ)) *
      Complex.exp (-z * (x : ℂ))) =
      w * Complex.exp (-z * (l : ℂ)) / (z * (z - 1)) := by
  have h₀ : 0 < (-z).re := by simpa
  have h₁ : 0 < (1-z).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hZ : z ≠ 0 := fun h => by simp [h] at hz
  have hZ₁ : z - 1 ≠ 0 := fun h => by
    have he : z = 1 := sub_eq_zero.mp h
    norm_num [he] at hz
  have he (x : ℝ) :
      w * (1 - (Real.exp (x - l) : ℂ)) * Complex.exp (-z * (x : ℂ)) =
      w * Complex.exp (-z * (x : ℂ)) -
        (w * Complex.exp (-(l : ℂ))) * Complex.exp ((1-z) * (x : ℂ)) := by
    rw [Complex.ofReal_exp,Complex.ofReal_sub]
    have hExp : Complex.exp ((x : ℂ)-(l : ℂ)) * Complex.exp (-z * (x : ℂ)) =
        Complex.exp (-(l : ℂ)) * Complex.exp ((1-z) * (x : ℂ)) := by
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 1
      ring
    rw [mul_sub,mul_one,sub_mul,mul_assoc w _ _,hExp,← mul_assoc]
  simp_rw [he]
  rw [← integral_Iic_eq_integral_Iio,integral_sub
    ((integrableOn_exp_mul_complex_Iic h₀ l).const_mul _)
    ((integrableOn_exp_mul_complex_Iic h₁ l).const_mul _),
    integral_const_mul,integral_const_mul,integral_exp_mul_complex_Iic h₀ l,
    integral_exp_mul_complex_Iic h₁ l]
  rw [show w*Complex.exp (-(l : ℂ))*(Complex.exp ((1-z)*(l : ℂ))/(1-z)) =
      w*Complex.exp (-z*(l : ℂ))/(1-z) by
    rw [← mul_div_assoc,mul_assoc w,← Complex.exp_add]
    congr 3
    ring]
  field_simp [hZ,hZ₁,show 1-z ≠ 0 by exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hZ₁))]
  ring

/-- The two opposite imaginary signs and the two strict real signs in
the affine parametrization put the Riccati quotient inside the unit disk. -/
theorem norm_affine_damped_riccati_ratio_lt_one {D q : ℂ}
    (hD : 0 < D.re) (hq : q.re < 0) (hSigns : D.im * q.im ≤ 0) :
    ‖(D+q)/(D-q)‖ < 1 := by
  have hNeg := mul_neg_of_pos_of_neg hD hq
  have hNorm : Complex.normSq (D+q) < Complex.normSq (D-q) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    nlinarith only [hNeg,hSigns]
  have hAbs : ‖D+q‖ < ‖D-q‖ := by
    rw [← Complex.sq_norm,← Complex.sq_norm] at hNorm
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)) hNorm
  have hDen : 0 < ‖D-q‖ := (norm_nonneg _).trans_lt hAbs
  rw [norm_div,div_lt_iff₀ hDen,one_mul]
  exact hAbs

/-- A right-hand affine tail dominated by an exponential has the exact
integrated budget used after the frequency cutoff. -/
theorem norm_dampedOracle_tail_le (f : ℝ → ℂ) {U b C : ℝ}
    (hb : 0 < b) (hM : AEStronglyMeasurable f (volume.restrict (Ioi U)))
    (hB : ∀ u ∈ Ioi U, ‖f u‖ ≤ C*Real.exp (-b*u)) :
    ‖∫ u in Ioi U, f u‖ ≤ C*Real.exp (-b*U)/b := by
  have hExp : IntegrableOn (fun u : ℝ => C*Real.exp (-b*u)) (Ioi U) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) U).const_mul C
  have hBody : IntegrableOn f (Ioi U) := hExp.mono' hM
    ((ae_restrict_mem measurableSet_Ioi).mono hB)
  calc
    _ ≤ ∫ u in Ioi U, ‖f u‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ u in Ioi U, C*Real.exp (-b*u) :=
      integral_mono_ae hBody.norm hExp ((ae_restrict_mem measurableSet_Ioi).mono hB)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hb),div_neg,neg_div,neg_neg,mul_div_assoc]

end DufetelleMath.MathematicalFinance
