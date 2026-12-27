/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Examples.ConstantCoefficients
import LSV.MainTheorems.CalibratedWeakExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A nonconstant local variance

The local variance is $a(t,x)=2+\sin x$. Its values lie in $[1,3]$ and its
first two weak price derivatives are $\cos x$ and $-\sin x$. The remaining
coefficients agree with the constant-coefficient example.
-/

open MeasureTheory Set Filter
open scoped ContDiff

namespace LSV.Examples

/-- Unit factor diffusion with bounded nonconstant local variance. -/
noncomputable def sinusoidalCoefficients (T : ℝ) : OriginalLSVCoefficientValues :=
  { constantCoefficients T with
    a := fun tx => 2 + Real.sin tx.2
    amax := 3
    amin_le_amax := by norm_num [constantCoefficients]
    a_measurable := measurable_const.add (Real.continuous_sin.measurable.comp measurable_snd)
    a_bounds := by
      intro t ht x
      change 1 ≤ 2 + Real.sin x ∧ 2 + Real.sin x ≤ 3
      exact ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩ }

private def sinusoidalSourceDerivatives (T : ℝ) :
    (sinusoidalCoefficients T).ClassicalSourceDerivatives :=
  { constantSourceDerivatives T with }

/-- The sinusoidal local variance admits a calibrated weak solution for every
positive horizon and deterministic initial state, with strictly positive
log-price densities at all positive times. -/
theorem sinusoidal_calibrated_weak_existence_with_positive_density (T : ℝ) (hT : 0 < T) (z₀ : ℝ × ℝ) :
    ∃ C : (sinusoidalCoefficients T).WholeSpaceDensityCurve hT 1 (by norm_num)
        (⟨Measure.dirac z₀, by infer_instance⟩ : ProbabilityMeasure (ℝ × ℝ)),
      ∃ H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes C,
      ∃ S : C.OriginalSDEPathLaw H, C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity := by
  refine (sinusoidalCoefficients T).calibrated_weak_existence_point hT z₀
    (sinusoidalSourceDerivatives T) 2 (by norm_num)
    (fun tx => Real.cos tx.2) (fun tx => -Real.sin tx.2)
    (Real.continuous_cos.measurable.comp measurable_snd)
    (Real.continuous_sin.measurable.comp measurable_snd).neg ?_ ?_ ?_
  · exact ae_of_all _ fun z => by
      rw [abs_neg]
      linarith [Real.abs_cos_le_one z.2, Real.abs_sin_le_one z.2]
  · refine ae_of_all _ fun t => ⟨?_, ?_⟩
    · change HasWeakScalarDerivative (fun x => 2 + Real.sin x) Real.cos
      have h : deriv (fun x => 2 + Real.sin x) = Real.cos := by
        funext x
        exact ((Real.hasDerivAt_sin x).const_add 2).deriv
      rw [← h]
      exact smooth_hasWeakScalarDerivative _ (contDiff_const.add Real.contDiff_sin)
    · rw [← Real.deriv_cos']
      exact smooth_hasWeakScalarDerivative _ Real.contDiff_cos
  · exact ae_of_all _ fun _ => continuous_const.add Real.continuous_sin

/-- Calibrated weak existence for the sinusoidal local variance. -/
theorem sinusoidal_calibrated_weak_existence (T : ℝ) (hT : 0 < T) (z₀ : ℝ × ℝ) :
    ∃ C : (sinusoidalCoefficients T).WholeSpaceDensityCurve hT 1 (by norm_num)
        (⟨Measure.dirac z₀, by infer_instance⟩ : ProbabilityMeasure (ℝ × ℝ)),
      ∃ H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes C,
      ∃ S : C.OriginalSDEPathLaw H, C.CalibratedSDEConclusions H S := by
  obtain ⟨C, H, S, hS, _⟩ := sinusoidal_calibrated_weak_existence_with_positive_density T hT z₀
  exact ⟨C, H, S, hS⟩

end LSV.Examples
