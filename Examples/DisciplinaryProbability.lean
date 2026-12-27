/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.StochasticCalculus.DeterministicRestart

/-! Compute the second moment of Brownian displacements after a restart. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace DufetelleMath.Examples

/-- The expected squared displacement after r, in the original coordinates. -/
theorem restarted_brownian_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) T → Ω → ℝ}
    (hW : LSV.FiniteHorizonBrownian T (hr.trans hrT) μ ℱ W)
    (t : Icc (0 : ℝ) (T - r)) :
    (∫ ω, (LSV.restartDisplacement hr hrT W t ω)^2 ∂μ) = t.1 := by
  have restarted := DufetelleMath.StochasticCalculus.brownian_restart hr hrT hW
  let variance : ℝ≥0 := ⟨t.1, t.2.1⟩
  have normalMoment := variance_fun_id_gaussianReal (μ := 0) (v := variance)
  rw [variance_eq_integral measurable_id'.aemeasurable] at normalMoment
  simp only [integral_id_gaussianReal, sub_zero] at normalMoment
  exact ((restarted.hasLaw t).integral_comp (f := fun x => x^2)
    (measurable_id.pow_const 2).aestronglyMeasurable).trans normalMoment

end DufetelleMath.Examples
