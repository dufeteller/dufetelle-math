/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceLocalization

/-! The density ratio in the adjoint price translation. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Logarithmic derivative of the smooth price localization. -/
noncomputable def cirPriceBandScore (j x : ℝ) : ℝ :=
  -(x-j)/Real.sqrt (1+(x-j)^2)

/-- The logarithmic score is uniformly bounded across localization centers. -/
theorem norm_cirPriceBandScore_le (j x : ℝ) : ‖cirPriceBandScore j x‖ ≤ 1 := by
  simpa only [cirPriceBandScore, Real.norm_eq_abs, neg_div, abs_neg] using
    (cirPriceBandWeight_logDeriv j x).2

/-- The derivative of the logarithmic price score. -/
theorem hasDerivAt_cirPriceBandScore (j x : ℝ) :
    HasDerivAt (cirPriceBandScore j) (-1/(Real.sqrt (1+(x-j)^2))^3) x := by
  have hp : 0 < 1+(x-j)^2 := by positivity
  have hs : 0 < Real.sqrt (1+(x-j)^2) := Real.sqrt_pos.2 hp
  have hN : HasDerivAt (fun y : ℝ => -(y-j)) (-1) x :=
    ((hasDerivAt_id x).sub_const j).neg
  have hD : HasDerivAt (fun y : ℝ => 1+(y-j)^2) (2*(x-j)) x := by
    simpa using (((hasDerivAt_id x).sub_const j).pow 2).const_add (1 : ℝ)
  refine (hN.fun_div (hD.sqrt hp.ne') hs.ne').congr_deriv ?_
  have he : (Real.sqrt (1+(x-j)^2))^2 = 1+(x-j)^2 := Real.sq_sqrt hp.le
  change (-1*Real.sqrt (1+(x-j)^2) - -(x-j)*(2*(x-j)/(2*Real.sqrt (1+(x-j)^2)))) /
    (Real.sqrt (1+(x-j)^2))^2 = _
  generalize Real.sqrt (1+(x-j)^2) = s at he hs ⊢
  field_simp
  nlinarith

/-- The logarithmic score is one-Lipschitz uniformly in the band center. -/
theorem cirPriceBandScore_lipschitz (j : ℝ) : LipschitzWith 1 (cirPriceBandScore j) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_cirPriceBandScore j x).differentiableAt)
    (fun x => ?_)
  have hs : 1 ≤ Real.sqrt (1+(x-j)^2) := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 1+(x-j)^2 by linarith [sq_nonneg (x-j)])
  have hs' : 0 < (Real.sqrt (1+(x-j)^2))^3 := pow_pos (zero_lt_one.trans_le hs) _
  have hp : 1 ≤ (Real.sqrt (1+(x-j)^2))^3 := one_le_pow₀ hs
  change ‖deriv (cirPriceBandScore j) x‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_cirPriceBandScore j x).deriv,Real.norm_eq_abs,abs_div,abs_of_pos hs',abs_neg,abs_one,
    div_le_one hs']
  exact hp

/-- The ratio furnished by transposing a price translation at the band weight. -/
noncomputable def cirPriceShiftWeight (j h x : ℝ) : ℝ :=
  cirPriceBandWeight j (x-h)/cirPriceBandWeight j x

/-- The band weight is smooth and strictly positive at every price. -/
theorem contDiff_cirPriceBandWeight (j : ℝ) : ContDiff ℝ ∞ (cirPriceBandWeight j) := by
  unfold cirPriceBandWeight
  have h : ContDiff ℝ ∞ (fun x : ℝ => 1+(x-j)^2) := by fun_prop
  exact (h.sqrt fun x => by positivity).neg.exp

/-- The density ratio in the transposed translation is smooth. -/
theorem contDiff_cirPriceShiftWeight (j h : ℝ) : ContDiff ℝ ∞ (cirPriceShiftWeight j h) := by
  have hC := contDiff_cirPriceBandWeight j
  have ht : ContDiff ℝ ∞ (fun x : ℝ => x-h) := by fun_prop
  exact (hC.comp ht).div hC (fun x => (Real.exp_pos (-(Real.sqrt (1+(x-j)^2)))).ne')

/-- The derivative of the ratio is its product with the difference of logarithmic scores. -/
theorem hasDerivAt_cirPriceShiftWeight (j h x : ℝ) :
    HasDerivAt (cirPriceShiftWeight j h)
      (cirPriceShiftWeight j h x*(cirPriceBandScore j (x-h)-cirPriceBandScore j x)) x := by
  let w := cirPriceBandWeight j
  let q := cirPriceBandScore j
  have hP (y : ℝ) : 0 < w y := Real.exp_pos _
  have hw (y : ℝ) : HasDerivAt w (w y*q y) y := by
    have e : (fun z => Real.exp (Real.log (w z))) = w := by
      funext z
      exact Real.exp_log (hP z)
    have hd := (cirPriceBandWeight_logDeriv j y).1.exp
    change HasDerivAt (fun z => Real.exp (Real.log (w z)))
      (Real.exp (Real.log (w y))*q y) y at hd
    rwa [e,Real.exp_log (hP y)] at hd
  have hh := (hw (x-h)).comp x ((hasDerivAt_id x).sub_const h)
  have hh' : HasDerivAt (fun y => w (y-h)) (w (x-h)*q (x-h)) x := by
    change HasDerivAt (w ∘ (fun y : ℝ => y-h)) (w (x-h)*q (x-h)) x
    convert hh using 1 <;> simp
  refine (hh'.fun_div (hw x) (hP x).ne').congr_deriv ?_
  change (w (x-h)*q (x-h)*w x-w (x-h)*(w x*q x))/(w x)^2 =
    w (x-h)/w x*(q (x-h)-q x)
  field_simp

/-- Uniform bounds for the ratio and its reciprocal. -/
theorem cirPriceShiftWeight_bounds (j h x : ℝ) :
    Real.exp (-|h|) ≤ cirPriceShiftWeight j h x ∧ cirPriceShiftWeight j h x ≤ Real.exp |h| := by
  have hP (y : ℝ) : 0 < cirPriceBandWeight j y := Real.exp_pos _
  constructor
  · apply (le_div_iff₀ (hP x)).2
    have hd := cirPriceBandWeight_translate_le j (x-h) h
    rw [sub_add_cancel] at hd
    have he := mul_le_mul_of_nonneg_left hd (Real.exp_nonneg (-|h|))
    rwa [← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at he
  · apply (div_le_iff₀ (hP x)).2
    simpa only [sub_eq_add_neg,abs_neg] using cirPriceBandWeight_translate_le j x (-h)

/-- The supremum bound for the localization density ratio. -/
theorem norm_cirPriceShiftWeight_le (j h x : ℝ) : ‖cirPriceShiftWeight j h x‖ ≤ Real.exp |h| := by
  have hp : 0 ≤ cirPriceShiftWeight j h x := div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hp]
  exact (cirPriceShiftWeight_bounds j h x).2

/-- The ratio differs from one by at most the translation length times its exponential bound. -/
theorem norm_cirPriceShiftWeight_sub_one_le (j h x : ℝ) :
    ‖cirPriceShiftWeight j h x-1‖ ≤ Real.exp |h| * |h| := by
  obtain ⟨h₀,h₁⟩ := cirPriceShiftWeight_bounds j h x
  have hE := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-|h|)) (Real.exp_nonneg |h|)
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hE
  have hneg := Real.add_one_le_exp (-|h|)
  have hm : |h| ≤ Real.exp |h| * |h| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp (abs_nonneg h)) (abs_nonneg h)
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith
  · rw [mul_add,mul_neg,mul_one] at hE
    linarith

/-- The ratio's price derivative is uniformly of first order in the translation length. -/
theorem norm_deriv_cirPriceShiftWeight_le (j h x : ℝ) :
    ‖deriv (cirPriceShiftWeight j h) x‖ ≤ Real.exp |h| * |h| := by
  have hs := (cirPriceBandScore_lipschitz j).dist_le_mul (x-h) x
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,show x-h-x = -h by ring,abs_neg] at hs
  have hpos : 0 ≤ cirPriceShiftWeight j h x := div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [(hasDerivAt_cirPriceShiftWeight j h x).deriv,Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
  exact mul_le_mul (cirPriceShiftWeight_bounds j h x).2 hs (abs_nonneg _) (Real.exp_nonneg _)

end DufetelleMath.MathematicalFinance
