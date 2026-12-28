/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import LSV.Calibration.Comparison.RankOne
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod

/-! # One-sided smoothing in the factor coordinate

An exponential translation bound controls the price metric after
resolvent smoothing. No density of the input probability is used.
See docs/FACTOR_RESOLVENT.md for the analytical comparison.
-/

open MeasureTheory Real
set_option autoImplicit false
namespace LSV.Calibration.Comparison.FactorResolvent

/-- Translation of the kernel at a fixed source, including its jump. -/
theorem kernel_shift {l y z a : ℝ} (ha : 0 ≤ a) :
    exp (-l*a)*(if z ≤ y-a then exp (-l*(y-a-z)) else 0) ≤
      (if z ≤ y then exp (-l*(y-z)) else 0) := by
  by_cases h : z ≤ y-a
  · rw [ite_eq_left h, ite_eq_left (show z ≤ y by linarith), ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  · rw [ite_eq_right h,mul_zero]
    split <;> positivity

/-- Transfer the shift inequality to the reciprocal weight. -/
theorem reciprocal_shift {l a s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : exp (-l*a)*s ≤ t) (u : ℝ) :
    (1/t)*(exp (-l*a/2)*u)^2 ≤ (1/s)*u^2 := by
  rw [mul_pow, sq (exp _), ← exp_add, show -l*a/2 + -l*a/2 = -l*a by ring]
  field_simp
  rw [neg_mul] at h
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg u)]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [SFinite μ] [IsProbabilityMeasure ν]

/-- Jensen with a probability of half the original exponential rate.
F is the damped translate. This also applies to other translation
averages with the same weighted square estimate. -/
theorem average_bound {F : Ω → Ξ → ℝ} {w : Ω → ℝ} {B : ℝ}
    (hw : ∀ x, 0 ≤ w x)
    (hi : ∀ᵐ x ∂μ, Integrable (F x) ν)
    (hs : ∀ᵐ x ∂μ, Integrable (fun z => F x z ^ 2) ν)
    (hp : Integrable (fun p : Ω × Ξ => w p.1 * (F p.1 p.2)^2) (μ.prod ν))
    (hb : ∀ᵐ z ∂ν, (∫ x, w x * (F x z)^2 ∂μ) ≤ B) :
    (∫ x, w x * (∫ z, F x z ∂ν)^2 ∂μ) ≤ B := by
  let G := fun p : Ω × Ξ => w p.1 * (F p.1 p.2)^2
  have h1 : (∫ x, w x * (∫ z, F x z ∂ν)^2 ∂μ) ≤ ∫ p, G p ∂μ.prod ν := by
    rw [integral_prod G hp]
    apply integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hw x) (sq_nonneg _))
      hp.integral_prod_left
    filter_upwards [hi,hs] with x hx hq
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hw x)
    have h := RankOne.mean_reserve (show (0:ℝ) ≤ 1 by norm_num) hx hq
    linarith
  apply h1.trans
  rw [integral_prod_symm G hp]
  simpa using integral_mono_ae hp.integral_prod_right (integrable_const B) hb

/-- The smoothed law inherits the kernel shift inequality, including
when the law has atoms. -/
theorem law_shift {P : Measure ℝ} [IsFiniteMeasure P] {l y a : ℝ}
    (hl : 0 ≤ l) (ha : 0 ≤ a) :
    exp (-l*a)*(∫ z, if z ≤ y-a then exp (-l*(y-a-z)) else 0 ∂P) ≤
      ∫ z, if z ≤ y then exp (-l*(y-z)) else 0 ∂P := by
  have hi (x : ℝ) : Integrable (fun z => if z ≤ x then exp (-l*(x-z)) else 0) P := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (Measurable.ite measurableSet_Iic
        (measurable_const.mul (measurable_const.sub measurable_id)).exp
        measurable_const).aestronglyMeasurable
    · split
      · rename_i h
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (sub_nonneg.mpr h)
      · simp
  rw [← integral_const_mul]
  exact integral_mono ((hi _).const_mul _) (hi _) (fun z => kernel_shift ha)

/-- Two coefficient errors are controlled by one smoothing parameter.
B measures the reference mismatch and C the commutator size. -/
theorem total_error {B C e x y : ℝ} (hc : 0 ≤ C)
    (ha : y ≤ (1+e)*x) :
    B*e*x + C*(x+y) ≤ (B*e+C*(2+e))*x := by
  linarith [mul_le_mul_of_nonneg_left ha hc]

end LSV.Calibration.Comparison.FactorResolvent
