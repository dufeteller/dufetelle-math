/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Probability curves represented by positive moment functionals -/

open MeasureTheory
open scoped CompactlySupported

namespace LSV

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- A positive moment functional with unit mass represents a probability. -/
theorem rieszMeasure_isProbability_of_one
    (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hΛ : Λ (CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const X (1 : ℝ))) = 1) :
    IsProbabilityMeasure (RealRMK.rieszMeasure Λ) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := RealRMK.integral_rieszMeasure Λ
    (CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const X (1 : ℝ)))
  rw [hΛ] at h
  change (∫ _x, (1 : ℝ) ∂RealRMK.rieszMeasure Λ) = 1 at h
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- The representing measure with its normalization. -/
noncomputable def rieszProbabilityOfOne
    (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hΛ : Λ (CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const X (1 : ℝ))) = 1) :
    ProbabilityMeasure X :=
  ⟨RealRMK.rieszMeasure Λ, rieszMeasure_isProbability_of_one Λ hΛ⟩

/-- Continuous moments of normalized positive functionals give a narrowly
continuous curve of their representing probability measures. -/
theorem continuous_riesz_probability_curve
    {T : Type*} [TopologicalSpace T] (Λ : T → C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hΛ : ∀ t, Λ t (CompactlySupportedContinuousMap.continuousMapEquiv
      (ContinuousMap.const X (1 : ℝ))) = 1)
    (hc : ∀ f : C_c(X, ℝ), Continuous (fun t => Λ t f)) :
    Continuous (fun t => rieszProbabilityOfOne (Λ t) (hΛ t)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  exact (hc (CompactlySupportedContinuousMap.continuousMapEquiv f.toContinuousMap)).congr
    (fun t => (RealRMK.integral_rieszMeasure (Λ t)
      (CompactlySupportedContinuousMap.continuousMapEquiv f.toContinuousMap)).symm)

end LSV
