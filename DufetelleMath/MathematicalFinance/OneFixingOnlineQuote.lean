import DufetelleMath.MathematicalFinance.OneFixingRFQCertificate

/-! A rational two-sided mark for realized put bid–ask replies. -/

open Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.TerminalDiameterHedge

open DufetelleMath.Optimization DufetelleMath.MeasureTheory

variable {I K J U V W : Type*} [Fintype K] [Fintype J] [Fintype I]
  [Fintype U] [Fintype V] [Fintype W] [DecidableEq J]
  (certificate : TerminalDiameterHedge K J) (market : RationalOneFixingMarket K)

/-- The conservative endpoint quotes can be evaluated without solving another program. -/
def replyBounds (bid ask : J → ℚ) : ℚ × ℚ :=
  (-certificate.lower.cost market + ∑ j, min (certificate.upper.query j * bid j) (certificate.upper.query j * ask j),
    certificate.upper.cost market + ∑ j, max (certificate.upper.query j * bid j) (certificate.upper.query j * ask j))

/-- The same precomputed hedge bounds a genuine price once the requested quotes
arrive. Quotes outside the ask set impose no restriction on the law. -/
theorem price_mem_replyBounds (book : RationalTerminalPayoff U V W) (queries : Finset J)
    (strike bid ask : J → ℚ) (cells : I → HalfOpenCell ℚ) (P : HalfOpenPartition I)
    (hP : P.cell = (fun i => (cells i).toReal)) (p : market.toReal.Law)
    (h : certificate.verify market book queries strike cells = true) (order : ∀ j, bid j ≤ ask j)
    (hbox : ∀ j ∈ queries, market.toReal.putPrice p (strike j : ℝ) ∈ Icc (bid j : ℝ) (ask j : ℝ)) :
    market.toReal.price p book.value ∈ Icc ((certificate.replyBounds market bid ask).1 : ℝ)
      ((certificate.replyBounds market bid ask).2 : ℝ) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp := certificate.upper.price_le market strike book 1 cells P hP h.1.1.2 h.1.1.1.1 p
  have hn := certificate.lower.price_le market strike book (-1) cells P hP h.1.2 h.1.1.1.2 p
  let signal := market.toReal.newPutValues (fun j => (strike j : ℝ)) p
  let term (j : J) : ℝ := if j ∈ queries then signal j else (bid j : ℝ)
  have hterms (j : J) : term j ∈ Icc (bid j : ℝ) (ask j : ℝ) := by
    by_cases hj : j ∈ queries
    · simpa only [term, hj, ite_true, signal, OneFixingMarket.newPutValues] using hbox j hj
    · simpa only [term, hj, ite_false] using
        (show (bid j : ℝ) ∈ Icc (bid j : ℝ) (ask j : ℝ) from ⟨le_rfl, Rat.cast_le.mpr (order j)⟩)
  let pos (j : J) : ℝ := certificate.upper.query j
  have he : dot pos term = dot pos signal := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ queries
    · simp [term, hj]
    · simp [term, pos, (h.2 j).2 hj]
  have hneg : dot (fun j => (certificate.lower.query j : ℝ)) signal = -(dot pos signal) := by
    have hq (j : J) : certificate.lower.query j = -certificate.upper.query j := (h.2 j).1
    simp only [dot, hq, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, pos]
  change ((1 : ℚ) : ℝ) * market.toReal.price p book.value ≤ _ + dot pos signal at hp
  change ((-1 : ℚ) : ℝ) * market.toReal.price p book.value ≤ _ +
    dot (fun j => (certificate.lower.query j : ℝ)) signal at hn
  simp only [Rat.cast_one, one_mul] at hp
  rw [hneg, Rat.cast_neg, Rat.cast_one, neg_one_mul] at hn
  obtain ⟨hl, hu⟩ := OneFixingMarket.dot_bounds_on_quote_box pos term
    (fun j => (bid j : ℝ)) (fun j => (ask j : ℝ)) hterms
  rw [he] at hl hu
  simp only [mem_Icc, replyBounds, Rat.cast_add, Rat.cast_neg, Rat.cast_sum, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨by linarith, by linarith⟩

/-- A rational check of the midpoint's absolute-error guarantee after a reply. -/
def checkReply (bid ask : J → ℚ) (tolerance : ℚ) : Bool :=
  let b := certificate.replyBounds market bid ask
  decide (b.2 - b.1 ≤ 2 * tolerance)

omit [DecidableEq J] in
theorem midpoint_error {bid ask : J → ℚ} {tolerance : ℚ}
    (h : certificate.checkReply market bid ask tolerance = true) {p : ℝ}
    (hp : p ∈ Icc ((certificate.replyBounds market bid ask).1 : ℝ) ((certificate.replyBounds market bid ask).2 : ℝ)) :
    |p - (((certificate.replyBounds market bid ask).1 + (certificate.replyBounds market bid ask).2) / 2 : ℚ)| ≤
      (tolerance : ℝ) := by
  let b := certificate.replyBounds market bid ask
  have hw : b.2 - b.1 ≤ 2 * tolerance := of_decide_eq_true h
  have hr : (b.2 : ℝ) - (b.1 : ℝ) ≤ 2 * (tolerance : ℝ) := by exact_mod_cast hw
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  change |p - ((b.1 : ℝ) + (b.2 : ℝ)) / 2| ≤ _
  have hl : (b.1 : ℝ) ≤ p := hp.1
  have hu : p ≤ (b.2 : ℝ) := hp.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DufetelleMath.MathematicalFinance.TerminalDiameterHedge

namespace DufetelleMath.MathematicalFinance.RationalOneFixingMarket

open DufetelleMath.Optimization _root_.MeasureTheory

variable {K J : Type*} [DecidableEq J] (market : RationalOneFixingMarket K)

/-- Add exactly the revealed bid–ask put quotes, with unrestricted bands elsewhere. -/
def afterReply (asked : Finset J) (strike bid ask : J → ℚ) : RationalOneFixingMarket (K ⊕ J) where
  forward := market.forward
  strikes := Sum.elim market.strikes strike
  quotes := Sum.elim market.quotes (fun j => if j ∈ asked then ⟨some (bid j), some (ask j)⟩
    else ⟨none, none⟩)

/-- The enlarged market describes exactly the laws compatible with the observed response. -/
theorem afterReply_admissible_iff (asked : Finset J) (strike bid ask : J → ℚ)
    (μ : ProbabilityMeasure ℝ) :
    (market.afterReply asked strike bid ask).toReal.Admissible μ ↔
      market.toReal.Admissible μ ∧ ∀ j ∈ asked,
        (∫ x, putPayoff (strike j : ℝ) x ∂(μ : Measure ℝ)) ∈ Icc (bid j : ℝ) (ask j : ℝ) := by
  constructor
  · intro hm
    refine ⟨⟨hm.1, hm.2.1, hm.2.2.1, fun k => hm.2.2.2 (.inl k)⟩, ?_⟩
    intro j hj
    simpa [afterReply, toReal, hj, Interval.toReal, Interval.Contains] using hm.2.2.2 (.inr j)
  · rintro ⟨hm, hj⟩
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    rintro (k | j)
    · exact hm.2.2.2 k
    · by_cases h : j ∈ asked
      · simpa [afterReply, toReal, h, Interval.toReal, Interval.Contains] using hj j h
      · simp [afterReply, toReal, h, Interval.toReal, Interval.Contains]

end DufetelleMath.MathematicalFinance.RationalOneFixingMarket
