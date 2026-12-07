import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Probability measures and integrals from finite nonnegative real weights. -/

namespace DufetelleMath.Probability

open MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- A real mass function is nonnegative and sums to one. -/
def IsFiniteProbabilityMass (mass : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ mass ω) ∧ (∑ ω, mass ω) = 1

noncomputable def IsFiniteProbabilityMass.toPMF {mass : Ω → ℝ}
    (h : IsFiniteProbabilityMass mass) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (mass ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => h.1 ω), h.2, ENNReal.ofReal_one])

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The probability measure with the specified weight at every point. -/
noncomputable def IsFiniteProbabilityMass.toMeasure {mass : Ω → ℝ}
    (h : IsFiniteProbabilityMass mass) : Measure Ω :=
  h.toPMF.toMeasure

instance IsFiniteProbabilityMass.isProbabilityMeasure {mass : Ω → ℝ} (h : IsFiniteProbabilityMass mass) :
    IsProbabilityMeasure h.toMeasure :=
  inferInstanceAs (IsProbabilityMeasure h.toPMF.toMeasure)

theorem IsFiniteProbabilityMass.integral_eq_sum {mass : Ω → ℝ}
    (h : IsFiniteProbabilityMass mass) (f : Ω → ℝ) :
    ∫ ω, f ω ∂h.toMeasure = ∑ ω, mass ω * f ω := by
  rw [IsFiniteProbabilityMass.toMeasure, PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [IsFiniteProbabilityMass.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.1 ω), smul_eq_mul]

theorem IsFiniteProbabilityMass.measureReal_eq_sum {mass : Ω → ℝ}
    (h : IsFiniteProbabilityMass mass) (s : Set Ω) :
    h.toMeasure.real s = ∑ ω, s.indicator mass ω := by
  classical
  have hs : MeasurableSet s := s.toFinite.measurableSet
  calc
    _ = ∫ ω in s, (1 : ℝ) ∂h.toMeasure := by simp
    _ = ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω ∂h.toMeasure := (integral_indicator hs).symm
    _ = ∑ ω, s.indicator mass ω := by
      rw [h.integral_eq_sum]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hw : ω ∈ s <;> simp [hw]

end DufetelleMath.Probability
