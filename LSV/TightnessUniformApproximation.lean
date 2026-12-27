/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic
import Foundations.Probability.Tightness

/-!
# Historical tightness import

This module retains the probability-measure theorem and its original
imports. The underlying tightness results are in Foundations.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
set_option autoImplicit false

namespace LSV

/-- The probability-measure formulation of tightness under uniform
approximation. The general theorem applies to arbitrary measures. -/
theorem isTight_of_uniform_approximation_in_probability
    {ι Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ι→ProbabilityMeasure Ω) (X : ι→Ω→E) (hX : ∀i, Measurable (X i))
    (happrox : ∀ r δ : ℝ, 0<r → 0<δ →
      ∃ Y : ι→Ω→E, (∀i, Measurable (Y i)) ∧
        IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (Y i))) ∧
        ∀i, (P i:Measure Ω) {ω | r<dist (X i ω) (Y i ω)} ≤ ENNReal.ofReal δ) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))) :=
  isTight_of_uniform_approximation_in_measure (fun i => (P i : Measure Ω)) X hX happrox

end LSV
