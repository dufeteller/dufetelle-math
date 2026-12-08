import Foundations.Probability.RationalAtomicLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Expectations computed by sparse atomic probability data. -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace DufetelleMath.Probability.RationalAtomicLaw

variable {I : Type*} [Fintype I] (law : RationalAtomicLaw I)

/-- Exact evaluation of a rational function under the finite rational law. -/
def expectation (f : ℚ → ℚ) : ℚ := ∑ i, law.mass i * f (law.node i)

theorem integrable (f : ℝ → ℝ) : Integrable f law.toMeasure := by
  unfold toMeasure
  apply integrable_finsetSum_measure.2
  intro i _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem integral (f : ℝ → ℝ) :
    ∫ x, f x ∂law.toMeasure = ∑ i, (law.mass i : ℝ) * f (law.node i : ℝ) := by
  unfold toMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (law.valid.1 i))]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- The arithmetic expectation equals the actual integral for a matching real payoff. -/
theorem integral_eq_expectation (f : ℝ → ℝ) (q : ℚ → ℚ)
    (h : ∀ i, f (law.node i : ℝ) = (q (law.node i) : ℝ)) :
    ∫ x, f x ∂law.toMeasure = (law.expectation q : ℝ) := by
  rw [law.integral]
  simp [expectation, h]

end DufetelleMath.Probability.RationalAtomicLaw
