/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Smooth price localization for the uniformly local CIR energies. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The smooth price weight on a band centered at `j`. -/
noncomputable def cirPriceBandWeight (j x : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (1 + (x-j)^2))

private theorem hasDerivAt_cirPriceBandDistance (j x : ℝ) :
    HasDerivAt (fun y => Real.sqrt (1 + (y-j)^2))
      ((x-j) / Real.sqrt (1 + (x-j)^2)) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + (y-j)^2) (2*(x-j)) x := by
    simpa only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id x).sub_const j).pow 2).const_add (1 : ℝ)
  have hp : 0 < 1+(x-j)^2 := by positivity
  refine (h.sqrt hp.ne').congr_deriv ?_
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The logarithmic score of the weight has the stated formula and is
uniformly bounded by one for every price and every band center. -/
theorem cirPriceBandWeight_logDeriv (j x : ℝ) :
    HasDerivAt (fun y => Real.log (cirPriceBandWeight j y))
      (-(x-j) / Real.sqrt (1 + (x-j)^2)) x ∧
    |(x-j) / Real.sqrt (1 + (x-j)^2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (1+(x-j)^2) := by positivity
  constructor
  · rw [show (fun y => Real.log (cirPriceBandWeight j y)) =
        -(fun y => Real.sqrt (1+(y-j)^2)) by funext y; simp [cirPriceBandWeight]]
    simpa only [neg_div] using (hasDerivAt_cirPriceBandDistance j x).neg
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)

private theorem cirPriceBandDistance_lipschitz (j : ℝ) :
    LipschitzWith 1 (fun y => Real.sqrt (1 + (y-j)^2)) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun y => (hasDerivAt_cirPriceBandDistance j y).differentiableAt)
    (fun y => ?_)
  rw [(hasDerivAt_cirPriceBandDistance j y).deriv]
  exact_mod_cast (cirPriceBandWeight_logDeriv j y).2

/-- Spatial translations act with the exact exponential comparison on
the localized weight. -/
theorem cirPriceBandWeight_translate_le (j x h : ℝ) :
    cirPriceBandWeight j (x+h) ≤ Real.exp |h| * cirPriceBandWeight j x := by
  have hdist := (cirPriceBandDistance_lipschitz j).dist_le_mul x (x+h)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, show x-(x+h) = -h by ring, abs_neg] at hdist
  rw [cirPriceBandWeight, cirPriceBandWeight, ← Real.exp_add, Real.exp_le_exp]
  have := (le_abs_self _).trans hdist
  linarith

/-- Comparison on each unit band with constants independent of the
center. The upper bound decays geometrically in the band distance. -/
theorem cirPriceBandWeight_unit_band_bounds (j k x : ℝ) (hx : x ∈ Ico k (k+1)) :
    Real.exp (-Real.sqrt 2) ≤ cirPriceBandWeight k x ∧
      cirPriceBandWeight j x ≤ Real.exp 1 * Real.exp (-|k-j|) := by
  have hxk : |x-k| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith only [hx.2]
  constructor
  · rw [cirPriceBandWeight, Real.exp_le_exp, neg_le_neg_iff]
    refine Real.sqrt_le_sqrt ?_
    have hs := pow_le_pow_left₀ (abs_nonneg _) hxk 2
    rw [sq_abs, one_pow] at hs
    linarith only [hs]
  · rw [cirPriceBandWeight, ← Real.exp_add, Real.exp_le_exp]
    have hTriangle : |k-j| ≤ |x-k| + |x-j| := by
      have h := abs_sub (x-k) (x-j)
      rw [show (x-k)-(x-j) = -(k-j) by ring, abs_neg] at h
      exact h
    have hSqrt : |x-j| ≤ Real.sqrt (1+(x-j)^2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith only [hTriangle, hSqrt, hxk]

/-- The exponential envelope on unit price bands is summable in both
directions. -/
theorem summable_cirPriceBandEnvelope :
    Summable (fun k : ℤ => Real.exp (-|(k : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h (n : ℕ) : Real.exp (-|(n : ℝ)|) = (Real.exp (-1))^n := by
    rw [abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]
    congr 1
    ring
  have hg : Summable (fun n : ℕ => (Real.exp (-1))^n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  constructor
  · simpa only [Int.cast_natCast, h] using hg
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, h] using hg

/-- A common nonnegative mass bound on the unit bands controls every
smooth localized price integral. The coefficient is one finite geometric
series shared by the entire family of centers. -/
theorem lintegral_cirPriceBandWeight_le_of_unit_band_bound
    (f : ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), f x) ≤ B) (j : ℤ) :
    (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x) * f x) ≤
      (ENNReal.ofReal (Real.exp 1) * ∑' k : ℤ, ENNReal.ofReal (Real.exp (-|(k : ℝ)|))) * B := by
  let band (k : ℤ) := Ico (k : ℝ) ((k : ℝ)+1)
  let weight (k : ℤ) := Real.exp 1 * Real.exp (-|(k : ℝ)-(j : ℝ)|)
  have cover : ⋃ k, band k = univ := iUnion_Ico_intCast ℝ
  have hb (k : ℤ) : (∫⁻ x in band k, ENNReal.ofReal (cirPriceBandWeight j x) * f x) ≤
      ENNReal.ofReal (weight k) * B := calc
    _ ≤ ∫⁻ x in band k, ENNReal.ofReal (weight k) * f x := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (k : ℝ)) (b := (k : ℝ)+1))]
        with x hx
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (cirPriceBandWeight_unit_band_bounds j k x hx).2) le_rfl
    _ = ENNReal.ofReal (weight k) * (∫⁻ x in band k, f x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (hB k)
  calc
    _ = ∫⁻ x in ⋃ k, band k, ENNReal.ofReal (cirPriceBandWeight j x) * f x := by rw [cover, Measure.restrict_univ]
    _ ≤ ∑' k, ∫⁻ x in band k, ENNReal.ofReal (cirPriceBandWeight j x) * f x :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k, ENNReal.ofReal (weight k) * B := ENNReal.tsum_le_tsum hb
    _ = _ := by
      simp only [weight, ENNReal.ofReal_mul (Real.exp_nonneg 1), mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← mul_assoc]
      have shift := (Equiv.subRight j).tsum_eq (fun k : ℤ => ENNReal.ofReal (Real.exp (-|(k : ℝ)|)))
      simpa only [Equiv.subRight_apply, Int.cast_sub, mul_assoc] using congrArg
        (fun s : ℝ≥0∞ => ENNReal.ofReal (Real.exp 1) * s * B) shift

/-- Conversely, the integral with the smooth weight at a band center
controls the ordinary mass on that band's interval. -/
theorem lintegral_unit_band_le_cirPriceBandWeight (f : ℝ → ℝ≥0∞) (j : ℤ) :
    ENNReal.ofReal (Real.exp (-Real.sqrt 2)) * (∫⁻ x in Ico (j : ℝ) ((j : ℝ)+1), f x) ≤
      ∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x) * f x := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (j : ℝ)) (b := (j : ℝ)+1))] with x hx
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (cirPriceBandWeight_unit_band_bounds j j x hx).1) le_rfl

/-- Finite common mass on the unit bands gives a finite mass under the
smooth weight at each center. -/
theorem lintegral_cirPriceBandWeight_lt_top_of_unit_band_bound
    (f : ℝ → ℝ≥0∞) {B : ℝ≥0∞} (hB₀ : B < ∞)
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), f x) ≤ B) (j : ℤ) :
    (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x) * f x) < ∞ :=
  (lintegral_cirPriceBandWeight_le_of_unit_band_bound f B hB j).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      summable_cirPriceBandEnvelope.tsum_ofReal_lt_top) hB₀)

/-- Translating the input by `h` in a weighted integral costs at most
`exp |h|`, uniformly across the localization centers. -/
theorem lintegral_cirPriceBandWeight_translate_le (f : ℝ → ℝ≥0∞) (j h : ℝ) :
    (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x) * f (x+h)) ≤
      ENNReal.ofReal (Real.exp |h|) * (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x) * f x) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j (x-h)) * f x := by
      simpa only [add_sub_cancel_right] using
        (lintegral_add_right_eq_self (μ := volume)
          (fun x => ENNReal.ofReal (cirPriceBandWeight j (x-h)) * f x) h)
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp |h|) * (ENNReal.ofReal (cirPriceBandWeight j x) * f x) := by
      refine lintegral_mono (fun x => ?_)
      have hw : cirPriceBandWeight j (x-h) ≤ Real.exp |h| * cirPriceBandWeight j x := by
        simpa only [sub_eq_add_neg, abs_neg] using cirPriceBandWeight_translate_le j x (-h)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem hasDerivAt_cirPriceBandWeight (j x : ℝ) :
    HasDerivAt (cirPriceBandWeight j)
      (cirPriceBandWeight j x * (-(x-j) / Real.sqrt (1+(x-j)^2))) x := by
  have h := (cirPriceBandWeight_logDeriv j x).1.exp
  have hEq : (fun y => Real.exp (Real.log (cirPriceBandWeight j y))) = cirPriceBandWeight j := by
    funext y
    exact Real.exp_log (Real.exp_pos _)
  have hPos : 0 < cirPriceBandWeight j x := Real.exp_pos _
  rwa [hEq, Real.exp_log hPos] at h

/-- The spatial derivative of the weighted affine coefficient is bounded
by a constant mass term plus a factor-weighted mass term. -/
theorem abs_deriv_cirLocalized_affine_drift_le
    {ν rate y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 ≤ y)
    (j : ℝ) (D c : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (hc : ContDiff ℝ 1 c)
    {CD Cc : ℝ} (hDb : ∀ x, |D x| + |deriv D x| ≤ CD) (hcb : ∀ x, |c x| + |deriv c x| ≤ Cc)
    (x : ℝ) :
    |deriv (fun x => cirPriceBandWeight j x * (D x*(rate*y/ν) + c x*(ν-rate*y))) x| ≤
      cirPriceBandWeight j x * (Cc*ν + (CD*rate/ν + Cc*rate)*y) := by
  let m := rate*y/ν
  let b := ν-rate*y
  let w := cirPriceBandWeight j x
  let score := -(x-j) / Real.sqrt (1+(x-j)^2)
  have hB : HasDerivAt (fun z => D z*m + c z*b) (deriv D x*m + deriv c x*b) x := by
    have hD' := (hD.differentiable (by norm_num) x).hasDerivAt
    have hc' := (hc.differentiable (by norm_num) x).hasDerivAt
    exact (hD'.mul_const m).fun_add (hc'.mul_const b)
  have hw : 0 < w := Real.exp_pos _
  have hm : 0 ≤ m := div_nonneg (mul_nonneg hr.le hy) hν.le
  have hs : |score| ≤ 1 := by
    simpa only [score, neg_div, abs_neg] using (cirPriceBandWeight_logDeriv j x).2
  have hderiv := ((hasDerivAt_cirPriceBandWeight j x).fun_mul hB).deriv
  change |deriv (fun x => cirPriceBandWeight j x * (D x*m + c x*b)) x| ≤ _
  rw [hderiv]
  change |w * score * (D x*m+c x*b) + w * (deriv D x*m+deriv c x*b)| ≤ _
  rw [show w * score * (D x*m+c x*b) + w * (deriv D x*m+deriv c x*b) =
    w * ((score*D x+deriv D x)*m+(score*c x+deriv c x)*b) by ring, abs_mul, abs_of_pos hw]
  apply mul_le_mul_of_nonneg_left _ hw.le
  have hDX : |score*D x+deriv D x| ≤ CD := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs (abs_nonneg (D x))) le_rfl).trans (hDb x)
  have hCX : |score*c x+deriv c x| ≤ Cc := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs (abs_nonneg (c x))) le_rfl).trans (hcb x)
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans hCX
  have hb : |b| ≤ ν+rate*y := by
    simpa only [b, abs_of_nonneg hν.le, abs_of_nonneg (mul_nonneg hr.le hy)] using abs_sub ν (rate*y)
  calc
    _ ≤ |(score*D x+deriv D x)*m| + |(score*c x+deriv c x)*b| := abs_add_le _ _
    _ ≤ CD*m + Cc*(ν+rate*y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hm]
      exact add_le_add (mul_le_mul_of_nonneg_right hDX hm) (mul_le_mul hCX hb (abs_nonneg _) hCc)
    _ = _ := by dsimp only [m]; ring

/-- The lower-order transport term costs a mass term and a
factor-weighted mass term, with their exact integration-by-parts factor of one half. -/
theorem abs_cirLocalized_transport_energy_le
    {ν rate y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 ≤ y)
    (j : ℝ) (D c : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (hc : ContDiff ℝ 1 c)
    {CD Cc : ℝ} (hDb : ∀ x, |D x| + |deriv D x| ≤ CD) (hcb : ∀ x, |c x| + |deriv c x| ≤ Cc)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hSupp : HasCompactSupport u) :
    |∫ x, cirPriceBandWeight j x * (D x*(rate*y/ν)+c x*(ν-rate*y))*u x*deriv u x| ≤
      (Cc*ν+(CD*rate/ν+Cc*rate)*y)/2 * ∫ x, cirPriceBandWeight j x*(u x)^2 := by
  let B (x : ℝ) := cirPriceBandWeight j x * (D x*(rate*y/ν)+c x*(ν-rate*y))
  let U (x : ℝ) := (u x)^2
  have hw : ContDiff ℝ 1 (cirPriceBandWeight j) := by
    unfold cirPriceBandWeight
    have h : ContDiff ℝ 1 (fun x : ℝ => 1+(x-j)^2) := by fun_prop
    exact (h.sqrt (fun x => by positivity)).neg.exp
  have hB : ContDiff ℝ 1 B := hw.mul ((hD.mul contDiff_const).add (hc.mul contDiff_const))
  have hU : ContDiff ℝ 1 U := hu.pow 2
  have hUS : HasCompactSupport U := by
    rw [show U = u*u by funext x; exact pow_two (u x)]
    exact hSupp.mul_left (f := u)
  have hInt₁ : Integrable (B * deriv U) :=
    (hB.continuous.mul hU.continuous_deriv_one).integrable_of_hasCompactSupport hUS.deriv.mul_left
  have hInt₂ : Integrable (deriv B * U) :=
    (hB.continuous_deriv_one.mul hU.continuous).integrable_of_hasCompactSupport hUS.mul_left
  have hInt₃ : Integrable (B * U) :=
    (hB.continuous.mul hU.continuous).integrable_of_hasCompactSupport hUS.mul_left
  have hParts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hB.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hU.differentiable (by norm_num) x).hasDerivAt) hInt₁ hInt₂ hInt₃
  have hDu (x : ℝ) : deriv U x = 2*u x*deriv u x := by
    change deriv (u^2) x = _
    simpa only [U, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((hu.differentiable (by norm_num) x).hasDerivAt).pow 2).deriv
  have hCoeff : (∫ x, B x*u x*deriv u x) = -(1/2)*(∫ x, deriv B x*U x) := by
    have h := integral_congr_ae (μ := volume) (Eventually.of_forall (fun x =>
      show B x*deriv U x = 2*(B x*u x*deriv u x) by rw [hDu]; ring))
    rw [integral_const_mul] at h
    linarith only [h, hParts]
  let C := Cc*ν+(CD*rate/ν+Cc*rate)*y
  have hWU : Integrable (fun x => cirPriceBandWeight j x * U x) :=
    (hw.continuous.mul hU.continuous).integrable_of_hasCompactSupport hUS.mul_left
  change |∫ x, B x*u x*deriv u x| ≤ C/2 * ∫ x, cirPriceBandWeight j x*U x
  rw [hCoeff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  calc
    _ ≤ (1/2) * (∫ x, |deriv B x*U x|) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by norm_num)
    _ ≤ (1/2) * ∫ x, C*(cirPriceBandWeight j x*U x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine integral_mono hInt₂.abs (hWU.const_mul C) (fun x => ?_)
      change |deriv B x*U x| ≤ C*(cirPriceBandWeight j x*U x)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u x) : 0 ≤ U x)]
      have hb := abs_deriv_cirLocalized_affine_drift_le hν hr hy j D c hD hc hDb hcb x
      calc
        _ ≤ (cirPriceBandWeight j x*C)*U x := mul_le_mul_of_nonneg_right hb (sq_nonneg (u x))
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

end DufetelleMath.MathematicalFinance
