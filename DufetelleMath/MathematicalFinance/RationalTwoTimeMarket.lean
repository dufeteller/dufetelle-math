import Foundations.Optimization.RationalCertificate
import Foundations.Probability.RationalTwoTimeLaw

/-!
# Certified pricing on prescribed two-time grids

The observations are exact rational functions of two fixing values, each
with a bid/ask interval. A market witness supplies joint masses. The
verification theorems identify its price with a genuine expectation
under a martingale probability measure.

A dual certificate for the induced finite linear problem gives a bound
uniformly over the corresponding martingale market on the given grids.
-/

open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Optimization DufetelleMath.Probability MeasureTheory

/-- Rational payoffs and their admissible market prices. -/
structure RationalTwoTimeMarket (K : Type*) where
  payoff : K → ℚ → ℚ → ℚ
  quote : K → Interval ℚ

namespace RationalTwoTimeMarket

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Price a two-fixing payoff by an exact weighted sum. -/
def price (tree : RationalTwoTimeLaw I J) (payoff : ℚ → ℚ → ℚ) : ℚ :=
  ∑ ω : I × J, tree.mass ω * payoff (tree.initial ω.1) (tree.terminal ω.2)

/-- A finite law satisfying the martingale equations and every market quote. -/
def Admissible (market : RationalTwoTimeMarket K) (tree : RationalTwoTimeLaw I J) : Prop :=
  tree.IsMartingale ∧ ∀ k, (market.quote k).Contains (price tree (market.payoff k))

/-- Check the table and all the quote intervals. -/
def verify (market : RationalTwoTimeMarket K) (tree : RationalTwoTimeLaw I J) : Bool :=
  tree.verify && decide (∀ k, (market.quote k).Contains (price tree (market.payoff k)))

@[simp] theorem verify_eq_true (market : RationalTwoTimeMarket K) (tree : RationalTwoTimeLaw I J) :
    market.verify tree = true ↔ market.Admissible tree := by
  simp [verify, Admissible]

section Measure

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The arithmetic price is the expectation under the represented finite law. -/
theorem integral_eq_price {tree : RationalTwoTimeLaw I J} (h : tree.IsMartingale)
    (payoff : ℚ → ℚ → ℚ) :
    ∫ ω : I × J, (payoff (tree.initial ω.1) (tree.terminal ω.2) : ℝ) ∂h.1.toMeasure =
      (price tree payoff : ℝ) :=
  h.1.integral_rat_eq_cast _

/-- An accepted market witness gives a martingale and genuine bid/ask constraints
under its associated probability measure. -/
theorem verify_sound {market : RationalTwoTimeMarket K} {tree : RationalTwoTimeLaw I J}
    (h : market.verify tree = true) :
    ∃ hLaw : IsRationalLaw tree.mass,
      Martingale tree.process RationalTwoTimeLaw.filtration hLaw.toMeasure ∧
      ∀ k, (market.quote k).toReal.Contains
        (∫ ω : I × J, (market.payoff k (tree.initial ω.1) (tree.terminal ω.2) : ℝ)
          ∂hLaw.toMeasure) := by
  have ha := (market.verify_eq_true tree).mp h
  refine ⟨ha.1.1, RationalTwoTimeLaw.martingale ha.1, fun k => ?_⟩
  rw [integral_eq_price ha.1 (market.payoff k), Interval.contains_toReal_cast]
  exact ha.2 k

end Measure

variable [DecidableEq I]

/-- The finite pricing problem with normalization, martingality and all quotes.
The grid specifies actual fixing values, including the values used at payoff
thresholds. -/
def pricingProblem (market : RationalTwoTimeMarket K) (first : I → ℚ) (last : J → ℚ)
    (payoff : ℚ → ℚ → ℚ) : LinearProblem (Option (I ⊕ K)) (I × J) ℚ where
  matrix o ω :=
    match o with
    | none => 1
    | some (.inl i) => if ω.1 = i then last ω.2 - first ω.1 else 0
    | some (.inr k) => market.payoff k (first ω.1) (last ω.2)
  rows o :=
    match o with
    | none => ⟨some 1, some 1⟩
    | some (.inl _) => ⟨some 0, some 0⟩
    | some (.inr k) => market.quote k
  objective ω := payoff (first ω.1) (last ω.2)
  massBudget := 1

omit [Fintype K] in
/-- Every admissible tree lies in the single finite LP defined by its grids. -/
theorem admissible_feasible (market : RationalTwoTimeMarket K) {tree : RationalTwoTimeLaw I J}
    (h : market.Admissible tree) (payoff : ℚ → ℚ → ℚ) :
    (market.pricingProblem tree.initial tree.terminal payoff).Feasible tree.mass := by
  refine ⟨h.1.1.1, ?_, h.1.1.2.le⟩
  intro o
  cases o with
  | none => simp [pricingProblem, Interval.Contains, multiply, dot, h.1.1.2]
  | some column =>
    cases column with
    | inl i =>
      have hi := h.1.2 i
      unfold RationalTwoTimeLaw.initialMass at hi
      have hzero : (∑ j, (tree.terminal j - tree.initial i) * tree.mass (i, j)) = 0 := by
        simpa [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul, mul_comm]
          using sub_eq_zero.mpr hi
      have hrow :
          (∑ ω : I × J, (if ω.1 = i then tree.terminal ω.2 - tree.initial ω.1 else 0) *
            tree.mass ω) = 0 := by
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ n : I, if n = i then ∑ j,
              (tree.terminal j - tree.initial i) * tree.mass (i, j) else 0 := by
            apply Finset.sum_congr rfl
            intro n _
            by_cases hn : n = i
            · subst n
              simp
            · simp [hn]
          _ = 0 := by simp [hzero]
      change (⟨some 0, some 0⟩ : Interval ℚ).Contains
        (∑ ω : I × J, (if ω.1 = i then tree.terminal ω.2 - tree.initial ω.1 else 0) * tree.mass ω)
      rw [hrow]
      simp [Interval.Contains]
    | inr k =>
      simpa only [pricingProblem, multiply, dot, price, mul_comm] using h.2 k

/-- Check both sides using upper certificates for the payoff and its negative. -/
def verifyPriceBounds (market : RationalTwoTimeMarket K) (first : I → ℚ) (last : J → ℚ)
    (payoff : ℚ → ℚ → ℚ)
    (lower upper : ℚ) (lowerCertificate upperCertificate : UpperCertificate (Option (I ⊕ K)) ℚ) :
    Bool :=
  (market.pricingProblem first last (fun x y => -payoff x y)).verifyUpper
    lowerCertificate (-lower) &&
  (market.pricingProblem first last payoff).verifyUpper upperCertificate upper

/-- A price certificate bounds every admissible tree on the grids passed to the verifier. -/
theorem verifyPriceBounds_sound (market : RationalTwoTimeMarket K)
    {tree : RationalTwoTimeLaw I J} (hm : market.Admissible tree) (payoff : ℚ → ℚ → ℚ)
    {lower upper : ℚ} {lowerCertificate upperCertificate : UpperCertificate (Option (I ⊕ K)) ℚ}
    (h : market.verifyPriceBounds tree.initial tree.terminal payoff lower upper
      lowerCertificate upperCertificate = true) :
    lower ≤ price tree payoff ∧ price tree payoff ≤ upper := by
  have hchecks := Bool.and_eq_true_iff.mp h
  have lo := (market.pricingProblem tree.initial tree.terminal (fun x y => -payoff x y)).verifyUpper_sound
    hchecks.1 (market.admissible_feasible hm (fun x y => -payoff x y))
  have hi := (market.pricingProblem tree.initial tree.terminal payoff).verifyUpper_sound
    hchecks.2 (market.admissible_feasible hm payoff)
  refine ⟨?_, ?_⟩
  · have hh : -price tree payoff ≤ -lower := by
      simpa [pricingProblem, dot, price, neg_mul, Finset.sum_neg_distrib, mul_comm] using lo
    exact neg_le_neg_iff.mp hh
  · simpa [pricingProblem, dot, price, mul_comm] using hi

end RationalTwoTimeMarket

end DufetelleMath.MathematicalFinance
