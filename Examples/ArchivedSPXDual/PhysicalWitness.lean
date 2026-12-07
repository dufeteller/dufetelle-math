import Examples.ArchivedSPXDual.Common

/-! A primal SPX path list interpreted in the physical market of the dual program. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance.RationalPathTree

open DufetelleMath.Probability

variable {I P K : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype K]
  (tree : RationalPathTree I P) [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Row martingality also holds when conditioning only on the physical price,
including when different labels have the same initial value. -/
private theorem conditionalMean_physical {market : RationalTwoTimeMarket K}
    (h : tree.verifyNormalizedMarket market = true) :
    let law := (tree.admissible_of_verifyNormalizedMarket h).1.1.toMeasure
    let x := fun ip : I × P => (tree.initial ip.1 : ℝ)
    let y := fun ip : I × P => (tree.terminal ip.2 : ℝ)
    law[y | MeasurableSpace.comap x inferInstance] =ᵐ[law] x := by
  dsimp only
  let hMart := (tree.admissible_of_verifyNormalizedMarket h).1
  let law := hMart.1.toMeasure
  let x := fun ip : I × P => (tree.initial ip.1 : ℝ)
  let y := fun ip : I × P => (tree.terminal ip.2 : ℝ)
  have hxLabels : Measurable[MeasurableSpace.comap (Prod.fst : I × P → I) inferInstance] x :=
    (measurable_of_finite (fun i => (tree.initial i : ℝ))).comp (comap_measurable Prod.fst)
  have hl : MeasurableSpace.comap (Prod.fst : I × P → I) inferInstance ≤
      (inferInstance : MeasurableSpace (I × P)) := measurable_fst.comap_le
  have hx : Measurable x := hxLabels.mono hl le_rfl
  change law[y | MeasurableSpace.comap x inferInstance] =ᵐ[law] x
  exact (condExp_condExp_of_le hxLabels.comap_le hl).symm.trans <|
    (condExp_congr_ae (RationalTwoTimeLaw.conditionalMean hMart)).trans <|
      (condExp_of_stronglyMeasurable hx.comap_le (comap_measurable x).stronglyMeasurable
        Integrable.of_finite).eventuallyEq

end DufetelleMath.MathematicalFinance.RationalPathTree

namespace DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.MathematicalFinance DufetelleMath.Optimization

private theorem quotedPut_cast (first last : Fixing) (q : Quote) (x y : ℚ) :
    ((market first last).payoff q x y : ℝ) = quotedPut first last q (x : ℝ) (y : ℝ) := by
  cases q <;> simp [market, quotedPut, putPayoff]

namespace FixingLaw

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]
  {first last : Fixing}

/-- Turn an accepted archived path list into a physical market law for the continuous bound. -/
noncomputable def ofPathTree (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) : FixingLaw first last (I × P) where
  law := (tree.admissible_of_verifyNormalizedMarket h).1.1.toMeasure
  probability := inferInstance
  initial ip := tree.initial ip.1
  terminal ip := tree.terminal ip.2
  initial_measurable := measurable_of_finite _
  terminal_measurable := measurable_of_finite _
  initial_integrable := .of_finite
  terminal_integrable := .of_finite
  initial_nonnegative := (tree.normalized_of_verifyNormalizedMarket h).1.mono fun _ hx => hx.1
  terminal_nonnegative := (tree.normalized_of_verifyNormalizedMarket h).1.mono fun _ hx => hx.2
  terminal_mean := (tree.normalized_of_verifyNormalizedMarket h).2.2
  conditional_mean := tree.conditionalMean_physical h
  put_quotes q := by
    let ha := tree.admissible_of_verifyNormalizedMarket h
    simp_rw [← quotedPut_cast]
    change ((market first last).quote q).toReal.Contains
      (∫ ip : I × P, ((market first last).payoff q
        (tree.toTree.initial ip.1) (tree.toTree.terminal ip.2) : ℝ) ∂ha.1.1.toMeasure)
    rw [RationalTwoTimeMarket.integral_eq_price ha.1, Interval.contains_toReal_cast]
    exact ha.2 q

/-- The achieved objective in the primal replay is the actual discounted contract price. -/
theorem ofPathTree_price (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true)
    (book : Book) (hf : 0 < first.forward) (hl : 0 < last.forward) :
    (ofPathTree tree h).price (thresholdContract book first last) = (tree.price (payoff book first last) : ℝ) := by
  let ha := tree.admissible_of_verifyNormalizedMarket h
  change (∫ ip : I × P, (thresholdContract book first last).value
    (tree.initial ip.1 : ℝ) (tree.terminal ip.2 : ℝ) ∂ha.1.1.toMeasure) = _
  simp_rw [← ThresholdPayoff.cast_valueRat, thresholdContract_valueRat book first last hf hl]
  exact (RationalTwoTimeMarket.integral_eq_price ha.1 (payoff book first last)).trans
    (congrArg (fun q : ℚ => (q : ℝ)) (tree.price_toTree (payoff book first last)))

end FixingLaw

end DufetelleMath.Examples.ArchivedSPXPrimal
