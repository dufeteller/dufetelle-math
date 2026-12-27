/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ContinuousPathPastFuture
import LSV.Classical.OriginalGlobalPriceMartingale
import LSV.PlanarCenteredProductMartingale

/-! Quadratic compensator of the centered exponential price on the original
canonical path law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The compensator of the exponential vanishes when log drift is minus half
the price covariance. -/
theorem generator_exponential_price (c : PlanarCoefficientField)
    (hDC : ∀ w, c.drift 0 w = -c.covariance 0 w / 2) (w : ℝ × (ℝ × ℝ)) :
    c.generator (fun z => Real.exp z.1) w = 0 := by
  rw [PlanarCoefficientField.generator_formula]
  simp only [exponential_price_partialX,
    exponential_price_partialY]
  simp only [partialX, partialY, fderiv_const, ContinuousLinearMap.zero_apply]
  norm_num [hDC]
  ring

/-- Applying the original generator to the square of the price gives the
actual variance density of the price itself. -/
theorem generator_exponential_price_square (c : PlanarCoefficientField)
    (hDC : ∀ w, c.drift 0 w = -c.covariance 0 w / 2)
    (w : ℝ × (ℝ × ℝ)) :
    c.generator (fun z => Real.exp z.1 * Real.exp z.1) w =
      (Real.exp w.2.1)^2 * c.covariance 0 w := by
  let f : ℝ × ℝ → ℝ := fun z => Real.exp z.1
  have hf : ContDiff ℝ ∞ f := by fun_prop
  rw [c.generator_smooth_product f f hf hf]
  simp only [f, generator_exponential_price c hDC, exponential_price_partialX,
    exponential_price_partialY, mul_zero, zero_mul, add_zero, zero_add]
  change c.covariance 0 w * Real.exp w.2.1 * Real.exp w.2.1 = _
  ring

/-- At every spatial exit the centered price and its square minus the
integrated price variance are true martingales. The centering handles the
original random initial price, with no price moment hypothesis. -/
theorem stopped_exponential_price_bracket
    (d : OriginalLSVCoefficientValues) {hT : 0 < d.T}
    (c : PlanarCoefficientField) (P : ProbabilityMeasure (VectorPath d.T))
    (hDC : ∀ w, c.drift 0 w = -c.covariance 0 w / 2)
    (hi : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (c.generator φ)
        ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
          (planarPathMarginal_continuous d.T hT.le P)))
    (hG : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale (c.pathGeneratorCompensated φ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure (VectorPath d.T))) (n : ℕ) :
    let μ : Measure (VectorPath d.T) := P
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let τ := planarPathExit d.T hT.le (n : ℝ)
    let S := fun t (u : VectorPath d.T) =>
      Real.exp (u (min t (τ u))).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1
    let Q := fun w : ℝ × (ℝ × ℝ) =>
      (Real.exp w.2.1)^2 * c.covariance 0 w
    Martingale S ℱ μ ∧ Martingale (fun t u => (S t u)^2 -
      planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) ℱ μ := by
  intro μ ℱ τ S Q
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  let f : ℝ × ℝ → ℝ := fun z => Real.exp z.1
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hS : Martingale S ℱ μ := by
    have hh := d.planar_smooth_generator_stopped_martingale_of_compact_tests hT
      c P hi hG f hf n
    simpa only [f, PlanarCoefficientField.pathGeneratorCompensated, planarPathCoefficientIntegral,
      generator_exponential_price c hDC, integral_zero, sub_zero] using hh
  have hS₂ : Martingale (fun t u => (f (u (min t (τ u))))^2 - (f (u t₀))^2 -
      planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) ℱ μ := by
    have hh := d.planar_smooth_generator_stopped_martingale_of_compact_tests hT
      c P hi hG (fun z => f z * f z) (hf.mul hf) n
    simpa only [f, PlanarCoefficientField.pathGeneratorCompensated, planarPathCoefficientIntegral,
      generator_exponential_price_square c hDC, t₀, Q, pow_two] using hh
  let A := fun u : VectorPath d.T => Real.exp (clip (n : ℝ) (u t₀).1)
  have hA : StronglyMeasurable[ℱ t₀] A := by
    apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t₀)
    apply planarPathPast_stronglyMeasurable t₀
    · exact Real.continuous_exp.comp ((continuous_clip (n : ℝ)).comp
        (continuous_fst.comp (by fun_prop)))
    · intro u v huv
      exact congrArg (fun z : ℝ × ℝ => Real.exp (clip (n : ℝ) z.1)) (huv t₀ le_rfl)
  have hAb (u : VectorPath d.T) : ‖A u‖ ≤ Real.exp (n : ℝ) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (clip_abs_le _ _ (Nat.cast_nonneg n)))
  have hz : ∀ t ≤ t₀, ∀ u, S t u = 0 := by
    intro t ht u
    have hh : t = t₀ := le_antisymm ht t.property.1
    change Real.exp (u (min t (τ u))).1 - Real.exp (u t₀).1 = 0
    rw [hh, min_eq_left (show t₀ ≤ τ u from (τ u).property.1), sub_self]
  have hAS := martingale_mul_after_zero μ ℱ S hS t₀ hz A hA
    (fun t => (hS.integrable t).bdd_mul ((hA.mono (ℱ.le t₀)).aestronglyMeasurable)
      (ae_of_all _ hAb))
  have hAe (t) (u : VectorPath d.T) : A u * S t u = f (u t₀) * S t u := by
    by_cases h : ‖u t₀‖ < (n : ℝ)
    · have hclip := clip_eq (n : ℝ) (u t₀).1 ((norm_fst_le (u t₀)).trans h.le)
      simp only [A, f, hclip]
    · have he : τ u = t₀ := planarPathExit_zero_of_initial_ge d.T hT.le (n : ℝ) u (le_of_not_gt h)
      have hh : S t u = 0 := by
        change Real.exp (u (min t (τ u))).1 - Real.exp (u t₀).1 = 0
        rw [he, min_eq_right (show t₀ ≤ t from t.property.1), sub_self]
      simp only [hh, mul_zero]
  refine ⟨hS, ?_⟩
  convert hS₂.sub (hAS.smul (2 : ℝ)) using 1
  funext t u
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (S t u)^2 - planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u =
    (f (u (min t (τ u))))^2 - (f (u t₀))^2 -
      planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u - 2 * (A u * S t u)
  rw [hAe]
  change (f (u (min t (τ u))) - f (u t₀))^2 - _ = _
  ring

end LSV.OriginalLSVCoefficientValues

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- Applying the original generator to the square of the price gives the
actual variance density of the price itself. -/
theorem original_generator_exponential_price_square (H : WholeSpaceGeneratorFluxes C)
    (w : ℝ × (ℝ × ℝ)) :
    (C.originalPathField H).generator (fun z => Real.exp z.1 * Real.exp z.1) w =
      (Real.exp w.2.1)^2 * d.wholeSpaceEffectiveVariance C.density w :=
  generator_exponential_price_square (C.originalPathField H) (fun _ => rfl) w

/-- At every spatial exit the centered price and its square minus the
integrated price variance are true martingales. The centering handles the
original random initial price, with no price moment hypothesis. -/
theorem OriginalCovariancePathLaw.stopped_exponential_price_bracket
    {H : WholeSpaceGeneratorFluxes C} (P : C.OriginalCovariancePathLaw H) (n : ℕ) :
    let μ : Measure (VectorPath d.T) := P.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let τ := planarPathExit d.T hT.le (n : ℝ)
    let S := fun t (u : VectorPath d.T) =>
      Real.exp (u (min t (τ u))).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1
    let Q := fun w : ℝ × (ℝ × ℝ) =>
      (Real.exp w.2.1)^2 * d.wholeSpaceEffectiveVariance C.density w
    Martingale S ℱ μ ∧ Martingale (fun t u => (S t u)^2 -
      planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) ℱ μ :=
  d.stopped_exponential_price_bracket (hT := hT) (C.originalPathField H) P.pathLaw (fun _ => rfl)
    (fun φ hφ hc => by
      rw [P.occupation.trans C.occupation.symm]
      exact C.originalPathField_generator_integrable H φ hφ hc)
    P.generator_martingales n

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
