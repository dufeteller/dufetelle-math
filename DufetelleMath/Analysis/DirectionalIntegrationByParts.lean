import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integration by parts with compactly supported tests in a fixed direction. -/

open MeasureTheory
open scoped ContDiff

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A compactly supported C¹ test permits integration by parts of a C¹ field
in any direction on a real normed space with an additive Haar measure. -/
theorem integral_mul_fderiv_eq_neg_fderiv_mul_of_compactSupport
    {p φ : E → ℝ} (hp : ContDiff ℝ 1 p) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, φ x * fderiv ℝ p x v ∂μ) = -(∫ x, fderiv ℝ φ x v * p x ∂μ) := by
  have hpv := (hp.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hφv := (hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hφv.mul hp.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_right)
    ((hφ.continuous.mul hpv).integrable_of_hasCompactSupport hc.mul_right)
    ((hφ.continuous.mul hp.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφ.differentiable one_ne_zero x)
    (fun x _ => hp.differentiable one_ne_zero x)

/-- Transferring two directional derivatives to a compact test reverses their order. -/
theorem integral_mul_fderiv_fderiv_eq_of_compactSupport
    {p φ : E → ℝ} (v w : E) (hp : ContDiff ℝ 1 p)
    (hpv : ContDiff ℝ 1 (fun x => fderiv ℝ p x v))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * fderiv ℝ (fun y => fderiv ℝ p y v) x w ∂μ) =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ φ y w) x v * p x ∂μ := by
  have hφw : ContDiff ℝ 1 (fun x => fderiv ℝ φ x w) :=
    (hφ.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiff_const
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_compactSupport hpv (hφ.of_le (by norm_num)) hc w,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_compactSupport hp hφw (hc.fderiv_apply ℝ w) v,
    neg_neg]

end DufetelleMath.Analysis
