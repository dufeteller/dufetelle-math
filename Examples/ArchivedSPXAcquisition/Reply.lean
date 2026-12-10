import Examples.ArchivedSPXAcquisition.Common

/-! Physical price bounds after observing the archived put quote. -/

open Set MeasureTheory
open scoped BigOperators

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information

open MathematicalFinance Optimization DufetelleMath.MeasureTheory TwoTimeCellMoments

/-- The extra put as a payoff on the dimensionless underlying at the chosen fixing. -/
noncomputable def PutRequest.normalizedPayoff (q : PutRequest) (first last : Fixing) (x y : ℝ) : ℝ :=
  putPayoff (q.normalizedStrike first last : ℝ) (if q.second then y else x)

/-- Its expectation under the same market law as the target price. -/
noncomputable def Model.normalizedRequestPrice {first last : Fixing} (m : Model first last)
    (q : PutRequest) : ℝ := ∫ z : ℝ × ℝ, q.normalizedPayoff first last z.1 z.2 ∂m.canonical.law

theorem Model.requestPrice_eq_mul_normalized {first last : Fixing}
    (m : Model first last) (q : PutRequest) :
    m.requestPrice q = (q.weight first last : ℝ) * m.normalizedRequestPrice q := by
  exact integral_const_mul _ _

/-- The path witness computes the normalized value in exact rational arithmetic. -/
theorem modelOfTree_normalizedRequestPrice {first last : Fixing} {I P : Type}
    [Fintype I] [Fintype P] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]
    (tree : RationalPathTree I P) (h : tree.verifyNormalizedMarket (market first last) = true)
    (q : PutRequest) (hw : q.weight first last ≠ 0) :
    (modelOfTree tree h).normalizedRequestPrice q =
      ((tree.price (q.payoffRat first last) / q.weight first last : ℚ) : ℝ) := by
  rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hw), mul_comm]
  rw [← Model.requestPrice_eq_mul_normalized, modelOfTree_requestPrice]

/-- Normalize the observed raw quote by the discounted forward of its own fixing. -/
def PutRequest.replyBand (q : PutRequest) (first last : Fixing) (bid ask : ℚ) : Interval ℚ :=
  let f := q.fixing first last
  ⟨some (bid / (f.discount * f.forward)), some (ask / (f.discount * f.forward))⟩

abbrev ReplyQuote := Quote ⊕ Unit

/-- The additional quote belongs to the selected fixing. The undisclosed quotes
and the payoff remain the ones used before the request. -/
def putReplyProgram {I J : Type*} (first last : Fixing) (P : I → HalfOpenCell ℚ)
    (Q : J → HalfOpenCell ℚ) (q : PutRequest) (bid ask : ℚ) (payout : ThresholdPayoff) :
    TransportProgram ℚ Unit Unit I J ReplyQuote Empty :=
  let base := outerMarket first last P Q (id : Unit → Unit) (fun _ => payout)
  { initialCell := P
    terminalCell := Q
    block := id
    quote
      | .inl r => base.quote r
      | .inr _ => if q.second then MarginalPieces.lastPut Q (q.normalizedStrike first last)
                  else MarginalPieces.firstPut P (q.normalizedStrike first last)
    quoteBand := fun _ => Sum.elim (base.quoteBand ()) (fun _ => q.replyBand first last bid ask)
    signal s _ := s.elim
    signalBand s := s.elim
    payoff := base.payoff }

/-- The received put band gives an additional linear market constraint for every
physical law. The accepted certificate applies on the full continuous domain. -/
theorem putReplyProgram_bounds {n m : ℕ} (first last : Fixing) (P : RationalCutGrid n) (Q : RationalCutGrid m)
    (q : PutRequest) (bid ask : ℚ) (payout : ThresholdPayoff)
    (hput1 : ∀ (i : Fin 11) j, (P.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true)
    (hput2 : ∀ (i : Fin 11) j, (Q.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true)
    (hp : payout.verifyPieces P.cell Q.cell = true)
    (hFirst : q.second = false → ∀ i, (P.cell i).verifyThreshold (q.normalizedStrike first last) = true)
    (hLast : q.second = true → ∀ j, (Q.cell j).verifyThreshold (q.normalizedStrike first last) = true)
    {certificate : UpperCertificate (TransportRows Unit Unit (Fin (n + 1)) (Fin (m + 1)) ReplyQuote Empty) ℚ}
    {bound : ℚ} (hcert : (putReplyProgram first last P.cell Q.cell q bid ask payout).verifyTransportUpper
      certificate bound = true)
    (priceLaw : Model first last)
    (hobs : (q.replyBand first last bid ask).toReal.Contains (priceLaw.normalizedRequestPrice q)) :
    priceLaw.canonical.price payout ≤ (bound : ℝ) := by
  let T := putReplyProgram first last P.cell Q.cell q bid ask payout
  let (k : ℕ) : MeasurableSpace (Fin k) := ⊤
  let (k : ℕ) : MeasurableSingletonClass (Fin k) := ⟨fun _ => trivial⟩
  let l := priceLaw.canonical
  let μ : Unit → Measure (ℝ × ℝ) := fun _ => l.law
  let X : Unit → ℝ × ℝ → ℝ := fun _ => l.initial
  let Y : Unit → ℝ × ℝ → ℝ := fun _ => l.terminal
  let payoff : Unit → ℝ → ℝ → ℝ := fun _ => payout.value
  let quote : ReplyQuote → ℝ → ℝ → ℝ := Sum.elim (quotedPut first last) (fun _ => q.normalizedPayoff first last)
  have hquotes : ∀ r, TransportProgram.Compatible P.partition Q.partition (T.toReal.quote r).toPayoff (quote r) := by
    rintro ((i | j) | ⟨⟩)
    · exact MarginalPieces.compatible_firstPut P.cell ((first.puts i).strike / first.forward)
        P.partition Q.partition rfl (hput1 i)
    · exact MarginalPieces.compatible_lastPut Q.cell ((last.puts j).strike / last.forward)
        P.partition Q.partition rfl (hput2 j)
    · change TransportProgram.Compatible P.partition Q.partition (T.toReal.quote (.inr ())).toPayoff
        (fun x y => putPayoff (q.normalizedStrike first last : ℝ) (if q.second then y else x))
      cases hs : q.second
      · simpa [T, putReplyProgram, TransportProgram.toReal, PutRequest.normalizedPayoff, hs] using
          MarginalPieces.compatible_firstPut P.cell (q.normalizedStrike first last)
            P.partition Q.partition rfl (hFirst hs)
      · simpa [T, putReplyProgram, TransportProgram.toReal, PutRequest.normalizedPayoff, hs] using
          MarginalPieces.compatible_lastPut Q.cell (q.normalizedStrike first last)
            P.partition Q.partition rfl (hLast hs)
  have hpayoff (h : Unit) : TransportProgram.Compatible P.partition Q.partition (T.toReal.payoff h) (payoff h) :=
    payout.compatible_of_verifyPieces P.cell Q.cell P.partition Q.partition rfl rfl hp
  have hband (b : Unit) (r : ReplyQuote) : (T.toReal.quoteBand b r).Contains
      (∫ ω, quote r (X b ω) (Y b ω) ∂μ b) := by
    rcases r with r | ⟨⟩
    · exact l.put_quotes r
    · exact hobs
  have hphys := @TransportProgram.exists_feasible_of_laws _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    T.toReal P.partition Q.partition rfl rfl id μ (fun _ => l.probability) X Y
    (fun _ => l.initial_measurable) (fun _ => l.terminal_measurable)
    (fun _ => l.initial_integrable) (fun _ => l.terminal_integrable)
    (fun _ => l.initial_nonnegative) (fun _ => l.terminal_nonnegative) (fun _ => l.terminal_mean)
    (fun _ => l.conditional_mean) (fun _ => ⟨rfl, rfl⟩) quote (fun (s : Empty) => s.elim) payoff
    hquotes (fun s => s.elim) hpayoff hband (fun s => s.elim)
  rw [TransportProgram.verifyTransportUpper_eq] at hcert
  have hu := T.verifyUpper_sound_for_laws hcert μ X Y payoff hphys
  simpa [μ, X, Y, payoff, FixingLaw.price] using hu

/-- All autocall prices after receiving the selected quote. -/
noncomputable def replyPrices (first last : Fixing) (q : PutRequest) (bid ask : ℚ) : Set ℝ :=
  {x | ∃ l : Model first last,
    (q.replyBand first last bid ask).toReal.Contains (l.normalizedRequestPrice q) ∧ l.price = x}

/-- The two observed-quote primal witnesses and signed duals bound the price range. -/
theorem replyDiameter_bracket {first last : Fixing} (q : PutRequest) (bid ask : ℚ)
    (high low : Model first last) (hhi : high.price ∈ replyPrices first last q bid ask)
    (hlo : low.price ∈ replyPrices first last q bid ask) (lower upper : ℚ)
    (hub : ∀ x ∈ replyPrices first last q bid ask, x ≤ (upper : ℝ))
    (hlb : ∀ x ∈ replyPrices first last q bid ask, (lower : ℝ) ≤ x) :
    sSup (replyPrices first last q bid ask) - sInf (replyPrices first last q bid ask) ∈
      Icc (high.price - low.price) ((upper : ℝ) - (lower : ℝ)) := by
  let prices := replyPrices first last q bid ask
  have hn : prices.Nonempty := ⟨_, hhi⟩
  exact ⟨sub_le_sub (le_csSup ⟨_, hub⟩ hhi) (csInf_le ⟨_, hlb⟩ hlo),
    sub_le_sub (csSup_le hn hub) (le_csInf hn hlb)⟩

end DufetelleMath.Examples.ArchivedSPXPrimal.Information
