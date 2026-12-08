import Foundations.Probability.RationalAtomicExpectation
import DufetelleMath.MathematicalFinance.OneFixingMarket

/-! Executable market verification for terminal probability laws. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Optimization DufetelleMath.Probability

/-- One observed market in units of payment at the sole fixing. -/
structure RationalOneFixingMarket (K : Type*) where
  forward : ℚ
  strikes : K → ℚ
  quotes : K → Interval ℚ

namespace RationalOneFixingMarket

variable {I K : Type*} [Fintype I] (market : RationalOneFixingMarket K)

noncomputable def toReal : OneFixingMarket K where
  forward := market.forward
  strikes := fun k => market.strikes k
  quotes := fun k => (market.quotes k).toReal

/-- Undiscounted rational put payoff. -/
def putRat (strike x : ℚ) : ℚ := max (strike - x) 0

@[simp] theorem cast_putRat (k x : ℚ) : (putRat k x : ℝ) = putPayoff (k : ℝ) (x : ℝ) := by
  simp [putRat, putPayoff, Rat.cast_max]

variable [Fintype K]

/-- Physically nonnegative support, exact forward and all market bands. -/
def verifyLaw (law : RationalAtomicLaw I) : Bool :=
  decide ((∀ i, 0 ≤ law.node i ∨ law.mass i = 0) ∧ law.expectation id = market.forward ∧
    ∀ k, (market.quotes k).Contains (law.expectation (putRat (market.strikes k))))

/-- An accepted finite law belongs to the actual real market. -/
noncomputable def lawOfAccepted (law : RationalAtomicLaw I) (h : market.verifyLaw law = true) : market.toReal.Law := by
  have hv : (∀ i, 0 ≤ law.node i ∨ law.mass i = 0) ∧ law.expectation id = market.forward ∧
      ∀ k, (market.quotes k).Contains (law.expectation (putRat (market.strikes k))) := of_decide_eq_true h
  refine ⟨law.probability, ?_, law.integrable id, ?_, ?_⟩
  · change ∀ᵐ x ∂law.toMeasure, 0 ≤ x
    rw [ae_iff]
    have he : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; exact not_le
    rw [he, law.toMeasure_apply _ measurableSet_Iio]
    apply Finset.sum_eq_zero
    intro i _
    rcases hv.1 i with hi | hi
    · have hreal : (0 : ℝ) ≤ (law.node i : ℝ) := Rat.cast_nonneg.mpr hi
      have hn : (law.node i : ℝ) ∉ Iio (0 : ℝ) := not_lt_of_ge hreal
      rw [indicator_of_notMem hn]

    · simp [hi]
  · change (∫ x, id x ∂law.toMeasure) = (market.forward : ℝ)
    rw [law.integral_eq_expectation id id (fun _ => rfl), hv.2.1]
  · intro k
    change (market.quotes k).toReal.Contains
      (∫ x, putPayoff (market.strikes k : ℝ) x ∂law.toMeasure)
    rw [law.integral_eq_expectation _ (putRat (market.strikes k)) (fun i => (cast_putRat _ _).symm),
      Interval.contains_toReal_cast]
    exact hv.2.2 k

/-- Exact payoff verification for the physical law constructed from the table. -/
theorem lawOfAccepted_price (law : RationalAtomicLaw I) (h : market.verifyLaw law = true)
    (p : ℝ → ℝ) (q : ℚ → ℚ) (hq : ∀ x : ℚ, p (x : ℝ) = (q x : ℝ)) :
    market.toReal.price (market.lawOfAccepted law h) p = (law.expectation q : ℝ) :=
  law.integral_eq_expectation p q (fun i => hq (law.node i))

end RationalOneFixingMarket

end DufetelleMath.MathematicalFinance
