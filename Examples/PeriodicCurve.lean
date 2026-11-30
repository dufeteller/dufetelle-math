import LSV.Periodic.WeakExistence

/-!
# A continuous periodic law

The periodic existence theorem supplies a probability curve on the normalized
torus and identifies its initial law.
-/

open MeasureTheory

namespace LSV.Examples

example (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ μ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)),
      Continuous μ ∧ μ 0 = g.initialTorusLaw := by
  obtain ⟨_, μ, hμ, hzero, _⟩ := g.exists_periodic_probability_curve hg
  exact ⟨μ, hμ, hzero⟩

end LSV.Examples
