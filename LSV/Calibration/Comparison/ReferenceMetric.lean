/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


/-! # Reference-density metric for weak versus strong comparison

Use the reference conditional probability as base measure. The signed
difference divided by its density has zero mean. Its A-weighted center
is the only scalar correction needed to split both fluxes.
See docs/REFERENCE_METRIC.md for the PDE argument.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.ReferenceMetric

/-- z is the square root of the ratio of conditional means.
The second component is smooth in the factor apart from c itself. -/
theorem flux_split {z : ℝ} (hz : 0 < z) (q f A c : ℝ) :
    let m := q*(z^2-1)
    A*(q+f) - z^2*A*q = A*(f-m) ∧
    c*(q+f) - z*c*q = c*(f-m) + m*(z/(1+z))*c := by
  dsimp
  constructor
  · ring
  · field_simp
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

/-- Subtracting any constant increases the unweighted norm by its
square because the conditional price marginals agree. -/
theorem reserve_identity {f : Ω → ℝ} (hi : Integrable f μ)
    (hs : Integrable (fun y => f y^2) μ) (hz : ∫ y, f y ∂μ = 0) (m : ℝ) :
    Integrable (fun y => (f y-m)^2) μ ∧
    (∫ y, (f y-m)^2 ∂μ) = (∫ y, f y^2 ∂μ) + m^2 := by
  have he : (fun y => (f y-m)^2) = fun y => f y^2 - 2*m*f y + m^2 := by
    funext y
    ring
  rw [he]
  refine ⟨(hs.sub (hi.const_mul _)).add (integrable_const _), ?_⟩
  have hsub : Integrable (fun y => f y^2 - 2*m*f y) μ := hs.sub (hi.const_mul _)
  rw [integral_add hsub (integrable_const _),
    integral_sub hs (hi.const_mul _), integral_const_mul, hz, integral_const]
  simp

omit [IsProbabilityMeasure μ] in
/-- Exact price pairing with a conditional variance, even when the
multipliers have arbitrarily large finite contrast. -/
theorem price_identity {f A : Ω → ℝ} {m : ℝ}
    (hi : Integrable (fun y => A y*(f y-m)) μ)
    (he : Integrable (fun y => A y*(f y-m)^2) μ)
    (hz : ∫ y, A y*(f y-m) ∂μ = 0) :
    (∫ y, f y*(A y*(f y-m)) ∂μ) = ∫ y, A y*(f y-m)^2 ∂μ := by
  have h : (fun y => f y*(A y*(f y-m))) =
      fun y => A y*(f y-m)^2 + m*(A y*(f y-m)) := by
    funext y
    ring
  rw [h,integral_add he (hi.const_mul _),integral_const_mul,hz,mul_zero,add_zero]

theorem price_reserve {f A : Ω → ℝ} {m a : ℝ} (ha : ∀ᵐ y ∂μ, a ≤ A y)
    (hf : Integrable f μ) (hs : Integrable (fun y => f y^2) μ)
    (h0 : ∫ y, f y ∂μ = 0)
    (hi : Integrable (fun y => A y*(f y-m)) μ)
    (he : Integrable (fun y => A y*(f y-m)^2) μ)
    (hz : ∫ y, A y*(f y-m) ∂μ = 0) :
    a*((∫ y, f y^2 ∂μ)+m^2) ≤ ∫ y, f y*(A y*(f y-m)) ∂μ := by
  obtain ⟨hr,hh⟩ := reserve_identity hf hs h0 m
  rw [price_identity hi he hz, ← hh, ← integral_const_mul]
  apply integral_mono_ae (hr.const_mul _) he
  filter_upwards [ha] with y hy
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

/-- The gap controls the principal covariance after removing its
one-dimensional correction. -/
theorem mixed_reserve {κ ρ : ℝ} (hr : |ρ| ≤ κ) (x y : ℝ) :
    (1-κ)*(x^2+y^2) ≤ x^2+y^2+2*ρ*x*y := by
  have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ x^2+y^2 by positivity)
  rcases le_total 0 ρ with hl|hl
  · rw [abs_of_nonneg hl] at h
    linarith [mul_nonneg hl (sq_nonneg (x+y))]
  · rw [abs_of_nonpos hl] at h
    linarith [mul_nonneg (neg_nonneg.mpr hl) (sq_nonneg (x-y))]

omit [IsProbabilityMeasure μ] in
/-- Covariance control persists under positive averaging. Apply to a
mollified section normalized by its local mass. -/
theorem averaged_gap {A d c : Ω → ℝ} {κ : ℝ}
    (ha : Integrable A μ) (hd : Integrable d μ) (hc : Integrable c μ)
    (hp : ∀ᵐ y ∂μ, ∀ x z : ℝ,
      0 ≤ κ*(A y*x^2+d y*z^2)+2*c y*x*z) (x z : ℝ) :
    0 ≤ κ*((∫ y, A y ∂μ)*x^2+(∫ y, d y ∂μ)*z^2)+2*(∫ y, c y ∂μ)*x*z := by
  have h : 0 ≤ ∫ y, κ*(A y*x^2+d y*z^2)+2*c y*x*z ∂μ :=
    integral_nonneg_of_ae (hp.mono fun y hy => hy x z)
  have hi : Integrable (fun y => A y*x^2+d y*z^2) μ :=
    (ha.mul_const _).add (hd.mul_const _)
  rw [integral_add (hi.const_mul _) (((hc.const_mul _).mul_const _).mul_const _),
    integral_const_mul, integral_add (ha.mul_const _) (hd.mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const,
    integral_mul_const,integral_const_mul] at h
  exact h

open scoped RealInnerProductSpace

/-- In a weighted Hilbert space, a logarithmic slope bound on the
weight gives a contraction for the full derivative of the resolvent. -/
theorem derivative_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v g : E) {L a : ℝ} (ha : 0 ≤ a) (hl : L ≤ a)
    (hip : -(L*‖v‖^2) ≤ 2*⟪g,v⟫) :
    ‖g‖ ≤ ‖g + a • v‖ := by
  have hh : ‖g‖^2 ≤ ‖g+a • v‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left hip ha,
      mul_le_mul_of_nonneg_right hl (show 0 ≤ a*‖v‖^2 by positivity)]
  nlinarith [norm_nonneg g, norm_nonneg (g+a • v)]

end LSV.Calibration.Comparison.ReferenceMetric
