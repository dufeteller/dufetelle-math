/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearOriginalGeneratorMartingales
import LSV.Interval.ClockGenerator
import LSV.Interval.PathConfinement

/-!
# Superposition with confinement for the selected equation

The linear construction is applied after normalization and pulled
back exactly. Its law has the prescribed marginals at every time,
solves the physical martingale problem and never exits the open band.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

theorem InteriorEquation.superposition [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C) (A : Target d) (he : PlanarEquation d μ p C)
    (hμ : P.Initial μ) :
    ∃ L : ProbabilityMeasure (Paths d.T), h.PathLaw L ∧
      ∀ᵐ z ∂(L : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I := by
  obtain ⟨c,H⟩ := h.exists_normalized A he
  obtain ⟨N,hm,hN⟩ := (h.changed c).exists_global_path_law_original_generator_martingales H
  have hh := h.pull_law c ((h.changed c).originalPathField H)
    (fun f => (h.changed c).originalPathField_generator_eq H f) N hm hN
  exact ⟨_,hh,hh.nonexit hμ⟩

end
end LSV.Interval
