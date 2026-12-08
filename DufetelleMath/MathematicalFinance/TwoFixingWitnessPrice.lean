import DufetelleMath.MathematicalFinance.RationalPathTree
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate

/-! Read primal witnesses on variable-depth put strips as prices under a genuine martingale law. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability DufetelleMath.Optimization

/-- The market of a semi-static portfolio can be used to verify a physical witness. -/
def FixingPutStrip.witnessMarket {K L : Type*} (first : FixingPutStrip K) (last : FixingPutStrip L) :
    RationalTwoTimeMarket (K ⊕ L) where
  quote := Sum.elim first.quote last.quote
  payoff
    | .inl k, x, _ => max (first.strike k - x) 0
    | .inr k, _, y => max (last.strike k - y) 0

namespace RationalPathTree

variable {I P K : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype K]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]
  (tree : RationalPathTree I P) {market : RationalTwoTimeMarket K}

/-- The expected physical value of a threshold payoff under the accepted path law. -/
noncomputable def actualPrice (h : tree.verifyNormalizedMarket market = true) (payout : ThresholdPayoff) : ℝ :=
  let witness := tree.admissible_of_verifyNormalizedMarket h
  ∫ ip : I × P, payout.value (tree.initial ip.1 : ℝ) (tree.terminal ip.2 : ℝ) ∂witness.1.1.toMeasure

/-- Rational arithmetic prices the original payoff including the correct point values at its thresholds. -/
theorem actualPrice_eq (h : tree.verifyNormalizedMarket market = true) (payout : ThresholdPayoff) :
    tree.actualPrice h payout = (tree.price payout.valueRat : ℝ) := by
  let witness := tree.admissible_of_verifyNormalizedMarket h
  unfold actualPrice
  simp_rw [← ThresholdPayoff.cast_valueRat]
  exact (RationalTwoTimeMarket.integral_eq_price witness.1 payout.valueRat).trans
    (congrArg (fun q : ℚ => (q : ℝ)) (tree.price_toTree payout.valueRat))

end RationalPathTree

end DufetelleMath.MathematicalFinance
