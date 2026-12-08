import DufetelleMath.MathematicalFinance.RationalTerminalPayoff
import DufetelleMath.MathematicalFinance.OneFixingHedge

/-! Executable one-fixing coverage on real prices, with independently signed quote costs. -/

open Set MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization
open RationalOneFixingMarket (putRat cast_putRat)

/-- A payoff superhedge with fixed cash, forward and old and candidate put positions. -/
structure TerminalPutHedge (K J : Type*) where
  cash : ℚ
  slope : ℚ
  old : K → ℚ
  query : J → ℚ

namespace TerminalPutHedge

variable {I K J U V W : Type*} [Fintype K] [Fintype J] [Fintype U] [Fintype V] [Fintype W]
  (hedge : TerminalPutHedge K J) (market : RationalOneFixingMarket K) (queryStrike : J → ℚ)

/-- The non-forward part of the market hedge is itself a piecewise affine payoff. -/
def puts : RationalTerminalPayoff (K ⊕ J) Empty Empty where
  cash := hedge.cash
  putStrike := Sum.elim market.strikes queryStrike
  putWeight := Sum.elim hedge.old hedge.query
  digitalStrike := Empty.elim
  digitalWeight := Empty.elim
  atomTarget := Empty.elim
  atomWeight := Empty.elim

/-- The affine difference between the hedge and the signed target on the open cell. -/
def residualLine (book : RationalTerminalPayoff U V W) (sign : ℚ) (cell : HalfOpenCell ℚ) : AffineLine ℚ :=
  let a := (hedge.puts market queryStrike).openLine cell
  let b := book.openLine cell
  ⟨hedge.slope + a.slope - sign * b.slope, a.intercept - sign * b.intercept⟩

variable [Fintype I]

/-- Check each exact knot, both adjacent open pieces, and the final right tail. -/
def verifyDomination (book : RationalTerminalPayoff U V W) (sign : ℚ) (cells : I → HalfOpenCell ℚ) : Bool :=
  decide (∀ i, let cell := cells i
    let a := hedge.puts market queryStrike
    a.verifyCuts cell = true ∧ book.verifyCuts cell = true ∧
      sign * book.valueRat cell.lower ≤ hedge.slope * cell.lower + a.valueRat cell.lower ∧
      (hedge.residualLine market queryStrike book sign cell).verifyFrom cell.lower cell.upper = true)

/-- The old market pays the worse side of each quoted put position. -/
def oldCap (k : K) : Option ℚ := (market.quotes k).support (hedge.old k)

def cost : ℚ := hedge.cash + hedge.slope * market.forward + ∑ k, (hedge.oldCap market k).getD 0

/-- No unavailable quotation may be used for a nonzero old position. -/
def verifyCost : Bool := decide (∀ k, (hedge.oldCap market k).isSome)

private theorem verifyDomination_cell_sound (book : RationalTerminalPayoff U V W) (sign : ℚ)
    (cells : I → HalfOpenCell ℚ) (h : hedge.verifyDomination market queryStrike book sign cells = true)
    (i : I) {x : ℝ} (hx : x ∈ (cells i).toReal) :
    (sign : ℝ) * book.value x ≤ (hedge.slope : ℝ) * x + (hedge.puts market queryStrike).value x := by
  let cell := cells i
  let a := hedge.puts market queryStrike
  have ht : ∀ i, let cell := cells i
      a.verifyCuts cell = true ∧ book.verifyCuts cell = true ∧
        sign * book.valueRat cell.lower ≤ hedge.slope * cell.lower + a.valueRat cell.lower ∧
        (hedge.residualLine market queryStrike book sign cell).verifyFrom cell.lower cell.upper = true :=
    of_decide_eq_true h
  obtain ⟨ha, hb, hp, hr⟩ := ht i
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · have hc : ((sign * book.valueRat cell.lower : ℚ) : ℝ) ≤
        ((hedge.slope * cell.lower + a.valueRat cell.lower : ℚ) : ℝ) := Rat.cast_le.mpr hp
    rw [← h0]
    simpa [a, cell, HalfOpenCell.toReal] using hc
  · have hupper (u : ℚ) (hu : u ∈ cell.upper) : x ≤ (u : ℝ) :=
      (hx.2 _ (Option.mem_map.mpr ⟨u, hu, rfl⟩)).le
    have hbnd := (hedge.residualLine market queryStrike book sign cell).verifyFrom_sound hr hx.1 hupper
    have he : (hedge.residualLine market queryStrike book sign cell).toReal.eval x =
        (hedge.slope : ℝ) * x + (a.openLine cell).toReal.eval x -
          (sign : ℝ) * (book.openLine cell).toReal.eval x := by
      dsimp only [residualLine, a, AffineLine.toReal, AffineLine.eval]
      push_cast
      ring
    rw [he, a.openLine_sound cell ha hx h0, book.openLine_sound cell hb hx h0] at hbnd
    linarith

/-- An accepted domination applies to every nonnegative settlement price. -/
theorem verifyDomination_sound (book : RationalTerminalPayoff U V W) (sign : ℚ)
    (cells : I → HalfOpenCell ℚ) (P : HalfOpenPartition I)
    (hP : P.cell = fun i => (cells i).toReal)
    (h : hedge.verifyDomination market queryStrike book sign cells = true) (x : ℝ) (hx : 0 ≤ x) :
    (sign : ℝ) * book.value x ≤ (hedge.cash : ℝ) + (hedge.slope : ℝ) * x +
      (∑ k, (hedge.old k : ℝ) * putPayoff (market.strikes k : ℝ) x) +
      ∑ j, (hedge.query j : ℝ) * putPayoff (queryStrike j : ℝ) x := by
  have hm := P.mem_index hx
  rw [hP] at hm
  have he := hedge.verifyDomination_cell_sound market queryStrike book sign cells h (P.index x) hm
  simpa [puts, RationalTerminalPayoff.value, Fintype.sum_sum_type, add_assoc, add_left_comm, add_comm] using he

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype W] in
/-- The static portion, with signed rollover at the market bids and asks. -/
noncomputable def staticReal : OneFixingMarket.StaticCertificate K where
  cash := hedge.cash
  slope := hedge.slope
  position k := hedge.old k
  caps k := (hedge.oldCap market k).getD 0

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype W] in
private theorem staticReal_cost : market.toReal.hedgeCost (hedge.staticReal market) = (hedge.cost market : ℝ) := by
  simp [OneFixingMarket.hedgeCost, staticReal, RationalOneFixingMarket.toReal, cost]

/-- The real price of the signed contract is bounded by the cost and its disclosed put exposure. -/
theorem price_le (book : RationalTerminalPayoff U V W) (sign : ℚ)
    (cells : I → HalfOpenCell ℚ) (P : HalfOpenPartition I)
    (hP : P.cell = fun i => (cells i).toReal)
    (h : hedge.verifyDomination market queryStrike book sign cells = true)
    (hc : hedge.verifyCost market = true) (law : market.toReal.Law) :
    (sign : ℝ) * market.toReal.price law book.value ≤ (hedge.cost market : ℝ) +
      dot (fun j => (hedge.query j : ℝ)) (market.toReal.newPutValues (fun j => (queryStrike j : ℝ)) law) := by
  have ha (k : K) : (market.quotes k).toReal.support (hedge.old k : ℝ) =
      some ((hedge.oldCap market k).getD 0 : ℝ) := by
    rw [Interval.support_toReal]
    change (hedge.oldCap market k).map (fun q : ℚ => (q : ℝ)) = _
    have he : ∀ k, (hedge.oldCap market k).isSome := of_decide_eq_true hc
    cases hk : hedge.oldCap market k with
    | none =>
      have hn := he k
      simp [hk] at hn
    | some c => simp
  have hb (x : ℝ) (hx : 0 ≤ x) : (sign : ℝ) * book.value x ≤
      market.toReal.hedgeValue (hedge.staticReal market) x +
        ∑ k, (hedge.query k : ℝ) * putPayoff (queryStrike k : ℝ) x := by
    exact hedge.verifyDomination_sound market queryStrike book sign cells P hP h x hx
  rw [← hedge.staticReal_cost market]
  exact market.toReal.signed_put_bound law
    (market.toReal.integrable_of_bounded law book.measurable_value book.abs_value_le)
    (fun j => (queryStrike j : ℝ)) (fun j => (hedge.query j : ℝ)) (hedge.staticReal market) (sign : ℝ) ha hb

end TerminalPutHedge

end DufetelleMath.MathematicalFinance
