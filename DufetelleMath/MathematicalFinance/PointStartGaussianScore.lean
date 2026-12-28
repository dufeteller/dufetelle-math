/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Scalar Gaussian obstructions at a point-start trace. -/

open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

/-- The constant-variance density for a scalar log-price started at x₀. -/
noncomputable def pointStartGaussianDensity (x₀ a t x : ℝ) : ℝ :=
  gaussianPDFReal (x₀ - a*t/2) (Real.toNNReal (a*t)) x

private noncomputable def logDensityExpanded (x₀ t x a : ℝ) : ℝ :=
  - Real.log ((2 * Real.pi * t)*a) / 2 -
    ((x-x₀)^2 / (2*t))*a⁻¹ - (x-x₀)/2 - a*t/8

theorem log_pointStartGaussianDensity (x₀ t x a : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Real.log (pointStartGaussianDensity x₀ a t x) = logDensityExpanded x₀ t x a := by
  rw [pointStartGaussianDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (mul_pos ha ht).le]
  have hc : 0 < 2 * Real.pi * (a*t) := by positivity
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hc).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt hc.le, Real.log_exp]
  unfold logDensityExpanded
  rw [show 2 * Real.pi * (a*t) = (2*Real.pi*t)*a by ring]
  field_simp [ha.ne',ht.ne']
  ring

/-- The relative score in the variance parameter for a Gaussian point start. -/
theorem hasDerivAt_log_pointStartGaussianDensity {x₀ t x a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun b => Real.log (pointStartGaussianDensity x₀ b t x))
      (-(1/(2*a)) + (x-x₀)^2/(2*a^2*t) - t/8) a := by
  let C := 2 * Real.pi * t
  let A := (x-x₀)^2 / (2*t)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hlog : HasDerivAt (fun b => Real.log (C*b)) ((C*a)⁻¹*C) a := by
    have hmul : HasDerivAt (fun b : ℝ => C*b) C a := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id a).const_mul C
    exact (Real.hasDerivAt_log (mul_pos hC ha).ne').comp a hmul
  have hInv : HasDerivAt (fun b : ℝ => b⁻¹) (-(a^2)⁻¹) a := hasDerivAt_inv ha.ne'
  have hTail : HasDerivAt (fun b : ℝ => b*t/8) (t/8) a := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id a).mul_const t).div_const 8
  have h := HasDerivAt.sub
    ((HasDerivAt.sub (hlog.neg.div_const 2) (hInv.const_mul A)).sub_const ((x-x₀)/2)) hTail
  have he : HasDerivAt (logDensityExpanded x₀ t x)
      (-(1/(2*a)) + (x-x₀)^2/(2*a^2*t) - t/8) a := by
    convert h using 1
    · rfl
    · dsimp only [A,C]
      field_simp [ha.ne', ht.ne', Real.pi_ne_zero]
      ring
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with b hb
  exact log_pointStartGaussianDensity x₀ t x b hb ht

/-- Even at a positive fixed time the relative variance score is unbounded
over the price coordinate. -/
theorem pointStartGaussian_score_unbounded {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x₀ B : ℝ) :
    ∃ x, B < -(1/(2*a)) + (x-x₀)^2/(2*a^2*t) - t/8 := by
  let c := 2*a^2*t
  let z := |B| + 1/(2*a) + t/8 + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  refine ⟨x₀ + Real.sqrt (c*z), ?_⟩
  rw [add_sub_cancel_left, Real.sq_sqrt (mul_nonneg hc.le hz)]
  change B < -(1/(2*a)) + (c*z)/c - t/8
  rw [mul_div_cancel_left₀ z hc.ne']
  dsimp only [z]
  linarith only [le_abs_self B]

/-- The square root of the Gaussian density has the ordinary spatial
derivative obtained from its Gaussian exponent. -/
theorem hasDerivAt_sqrt_gaussianPDFReal (m x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasDerivAt (fun y => Real.sqrt (gaussianPDFReal m v y))
      (-(x-m)/(2*v) * Real.sqrt (gaussianPDFReal m v x)) x := by
  let c := (Real.sqrt (2*Real.pi*v))⁻¹
  let k (y : ℝ) := -(y-m)^2/(4*v)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hv₀ : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hf (y : ℝ) : Real.sqrt (gaussianPDFReal m v y) = Real.sqrt c * Real.exp (k y) := by
    change Real.sqrt (c * Real.exp (-(y-m)^2 / (2*v))) = _
    rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow (Real.exp _),
      ← Real.exp_mul]
    congr 2
    dsimp only [k]
    field_simp [hv₀]
    ring
  have hk : HasDerivAt k (-(x-m)/(2*v)) x := by
    have h := (((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (4*v : ℝ)
    convert h using 1
    · rfl
    · simp only [id_eq]
      field_simp [hv₀]
      ring
  have h := (hk.exp).const_mul (Real.sqrt c)
  simp_rw [hf]
  convert h using 1
  ring

/-- The integral of the squared spatial derivative of the square-root
density is one fourth of the inverse variance. -/
theorem integral_sq_deriv_sqrt_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x, (deriv (fun y => Real.sqrt (gaussianPDFReal m v y)) x)^2) = 1/(4*v) := by
  have hv₀ : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have he (x : ℝ) : (deriv (fun y => Real.sqrt (gaussianPDFReal m v y)) x)^2 =
      gaussianPDFReal m v x * ((4*(v : ℝ)^2)⁻¹ * (x-m)^2) := by
    rw [(hasDerivAt_sqrt_gaussianPDFReal m x hv).deriv, mul_pow,
      Real.sq_sqrt (gaussianPDFReal_nonneg m v x)]
    field_simp [hv₀]
    ring
  have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp_rw [he]
  calc
    _ = ∫ x, ((4*(v : ℝ)^2)⁻¹ * (x-m)^2) ∂gaussianReal m v := by
      let f (x : ℝ) : ℝ := (4*(v : ℝ)^2)⁻¹ * (x-m)^2
      have h := integral_gaussianReal_eq_integral_smul (μ := m) (f := f) hv
      change (∫ x, f x ∂gaussianReal m v) = ∫ x, gaussianPDFReal m v x * f x at h
      exact h.symm
    _ = _ := by
      rw [integral_const_mul, hvar]
      field_simp [hv₀]

/-- The point-start scalar energy is exactly the scale `1/(4 a t)`. -/
theorem integral_sq_deriv_sqrt_pointStartGaussianDensity (x₀ : ℝ) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (∫ x, (deriv (fun y => Real.sqrt (pointStartGaussianDensity x₀ a t y)) x)^2) =
      1/(4*a*t) := by
  have hne : Real.toNNReal (a*t) ≠ 0 := by
    exact (Real.toNNReal_pos.mpr (mul_pos ha ht)).ne'
  change (∫ x, (deriv (fun y => Real.sqrt
    (gaussianPDFReal (x₀-a*t/2) (Real.toNNReal (a*t)) y)) x)^2) = _
  rw [integral_sq_deriv_sqrt_gaussianPDFReal _ hne, Real.coe_toNNReal _ (mul_pos ha ht).le, mul_assoc]

/-- The Gaussian spatial energy scale has a nonintegrable time singularity
at the point start. -/
theorem not_intervalIntegrable_pointStartGaussian_energy {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ¬ IntervalIntegrable (fun t : ℝ => 1/(4*a*t)) volume 0 T := by
  intro h
  have he (t : ℝ) : (4*a) * (1/(4*a*t)) = t⁻¹ := by
    rw [one_div, mul_inv_rev]
    have hane : 4*a ≠ 0 := by positivity
    rw [mul_left_comm, mul_inv_cancel₀ hane, mul_one]
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 T := by
    simpa only [he] using h.const_mul (4*a)
  rcases intervalIntegrable_inv_iff.mp hi with heq | hmem
  · exact hT.ne' heq.symm
  · exact hmem (by simp [hT.le])

end DufetelleMath.MathematicalFinance
