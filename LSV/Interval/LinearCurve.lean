/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import LSV.SmoothDivergence
import LSV.FiniteJumpL1Compactness

/-!
# The linear evolution needed after calibration

All four coefficient fields are arbitrary Borel functions of time
and both spatial variables. The uniform bound concerns their means
under the selected law, not their pointwise values. It is an intermediate
property obtained by a deterministic change of time.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

structure LinearCurve {T : ℝ} (_hT : 0 < T) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) where
  law : ℝ → ProbabilityMeasure (ℝ × ℝ)
  continuous : Continuous law
  initial : law 0 = μ₀
  density : ℝ × (ℝ × ℝ) → ℝ
  measurable : Measurable density
  nonnegative : ∀ w, 0 ≤ density w
  density_slices : ∀ᵐ t ∂compactTimeMeasure T, (law t : Measure (ℝ × ℝ)) =
    volume.withDensity (fun z => ENNReal.ofReal (density (t,z)))
  A : ℝ × (ℝ × ℝ) → ℝ
  M : ℝ × (ℝ × ℝ) → ℝ
  E : ℝ × (ℝ × ℝ) → ℝ
  drift : ℝ × (ℝ × ℝ) → ℝ

namespace LinearCurve
variable {T : ℝ} {hT : 0 < T} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
  (C : LinearCurve hT μ₀)

def generatorCoefficientVector : Fin 4 → ℝ × (ℝ × ℝ) → ℝ :=
  ![C.A,C.M,C.E,C.drift]

def generatorFluxVector (i : Fin 4) (w : ℝ × (ℝ × ℝ)) :=
  C.generatorCoefficientVector i w * C.density w

def generator (φ : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) :=
  C.A w * (partialX (partialX φ) w.2 - partialX φ w.2) / 2 +
    C.M w * partialY (partialX φ) w.2 + C.E w * partialY (partialY φ) w.2 / 2 +
    C.drift w * partialY φ w.2

structure Equation : Prop where
  borel : ∀ i, Measurable (C.generatorCoefficientVector i)
  norm : ∀ᵐ t ∂compactTimeMeasure T, ∀ i,
    Integrable (fun z => C.generatorCoefficientVector i (t,z)) (C.law t : Measure (ℝ × ℝ)) ∧
    (∫ z, ‖C.generatorCoefficientVector i (t,z)‖ ∂(C.law t : Measure (ℝ × ℝ))) ≤ 1
  psd : ∀ᵐ t ∂compactTimeMeasure T, ∀ᵐ z ∂(C.law t : Measure (ℝ × ℝ)), ∀ u v : ℝ,
    0 ≤ C.A (t,z)*u^2 + 2*C.M (t,z)*u*v + C.E (t,z)*v^2
  evolution : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t ∈ Icc 0 T, (∫ z, φ z ∂(C.law t : Measure (ℝ × ℝ))) =
      (∫ z, φ z ∂(μ₀ : Measure (ℝ × ℝ))) +
      ∫ s in Ioc 0 t, ∫ z, C.generator φ (s,z) ∂(C.law s : Measure (ℝ × ℝ))

end LinearCurve
end
end LSV.Interval
