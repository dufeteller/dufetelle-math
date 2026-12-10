import Examples.ArchivedSPXSignalDiameters.Common
import DufetelleMath.MathematicalFinance.MarketWitnessReuse

/-! Physical prices and affine cell representations for the held-out SPX puts. -/

open Set MeasureTheory
open scoped BigOperators

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information

open MathematicalFinance Optimization DufetelleMath.MeasureTheory TwoTimeCellMoments

/-- The selected fixing and the raw strike of a put withheld from the market. -/
structure PutRequest where
  second : Bool
  strike : ℚ

def PutRequest.fixing (q : PutRequest) (first last : Fixing) : Fixing :=
  if q.second then last else first

def PutRequest.weight (q : PutRequest) (first last : Fixing) : ℚ :=
  let f := q.fixing first last
  f.discount * f.forward / 4400

def PutRequest.normalizedStrike (q : PutRequest) (first last : Fixing) : ℚ :=
  q.strike / (q.fixing first last).forward

def PutRequest.payoffRat (q : PutRequest) (first last : Fixing) (x y : ℚ) : ℚ :=
  q.weight first last * max (q.normalizedStrike first last - (if q.second then y else x)) 0

noncomputable def PutRequest.payoff (q : PutRequest) (first last : Fixing) (x y : ℝ) : ℝ :=
  (q.weight first last : ℝ) * putPayoff (q.normalizedStrike first last : ℝ) (if q.second then y else x)

theorem PutRequest.cast_payoffRat (q : PutRequest) (first last : Fixing) (x y : ℚ) :
    (q.payoffRat first last x y : ℝ) = q.payoff first last (x : ℝ) (y : ℝ) := by
  cases h : q.second <;> simp [PutRequest.payoffRat, PutRequest.payoff, putPayoff, h]

/-- The normalized price contribution is the raw discounted put divided by 4400. -/
theorem PutRequest.payoff_eq_raw (q : PutRequest) (first last : Fixing) (x y : ℝ)
    (hf : 0 < (q.fixing first last).forward) :
    q.payoff first last x y = ((q.fixing first last).discount : ℝ) / 4400 *
      putPayoff (q.strike : ℝ) ((q.fixing first last).forward * (if q.second then y else x)) := by
  let f := q.fixing first last
  let z : ℝ := if q.second then y else x
  have hfR : 0 < (f.forward : ℝ) := Rat.cast_pos.mpr hf
  have hscale : (f.forward : ℝ) * putPayoff (q.strike / f.forward : ℚ) z =
      putPayoff (q.strike : ℝ) ((f.forward : ℝ) * z) := by
    simp only [putPayoff, Rat.cast_div, mul_max_of_nonneg _ _ hfR.le, mul_zero]
    congr 1
    field_simp [hfR.ne']
  change ((f.discount * f.forward / 4400 : ℚ) : ℝ) * putPayoff (q.strike / f.forward : ℚ) z = _
  push_cast
  rw [← hscale]
  push_cast
  ring

/-- The exact value of a held-out put under a market law. -/
noncomputable def Model.requestPrice {first last : Fixing} (m : Model first last) (q : PutRequest) : ℝ :=
  ∫ z : ℝ × ℝ, q.payoff first last z.1 z.2 ∂m.canonical.law

/-- A path witness computes the physical price of the held-out put. -/
theorem modelOfTree_requestPrice {first last : Fixing} {I P : Type}
    [Fintype I] [Fintype P] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]
    (tree : RationalPathTree I P) (h : tree.verifyNormalizedMarket (market first last) = true)
    (q : PutRequest) : (modelOfTree tree h).requestPrice q = (tree.price (q.payoffRat first last) : ℝ) := by
  let law := FixingLaw.ofPathTree tree h
  have hmeas : Measurable (fun z : ℝ × ℝ => q.payoff first last z.1 z.2) := by
    cases he : q.second <;> simp only [PutRequest.payoff, putPayoff, he, Bool.false_eq_true, ite_false, ite_true]
    all_goals fun_prop
  change (∫ z : ℝ × ℝ, q.payoff first last z.1 z.2 ∂law.law.map law.jointPrices) = _
  rw [integral_map law.measurable_jointPrices.aemeasurable hmeas.aestronglyMeasurable]
  let ht := tree.admissible_of_verifyNormalizedMarket h
  change (∫ ip : I × P, q.payoff first last (tree.initial ip.1 : ℝ) (tree.terminal ip.2 : ℝ)
    ∂ht.1.1.toMeasure) = _
  simp_rw [← PutRequest.cast_payoffRat]
  exact (RationalTwoTimeMarket.integral_eq_price ht.1 _).trans
    (congrArg (fun q' : ℚ => (q' : ℝ)) (tree.price_toTree _))

private def scaledPieces {I J : Type*} (a : ℚ) (p : PayoffPieces ℚ I J) : PayoffPieces ℚ I J :=
  ⟨fun i => a * p.constant i, fun i => a * p.initialSlope i,
    fun i j => a * p.terminalConstant i j, fun i j => a * p.terminalSlope i j⟩

private theorem compatible_scaledPieces {I J : Type*} (P : HalfOpenPartition I) (Q : HalfOpenPartition J)
    (a : ℚ) (pieces : PayoffPieces ℚ I J) (f : ℝ → ℝ → ℝ)
    (h : TransportProgram.Compatible P Q pieces.toReal f) :
    TransportProgram.Compatible P Q (scaledPieces a pieces).toReal (fun x y => (a : ℝ) * f x y) := by
  intro i j x y hx hy
  change (a : ℝ) * f x y = _
  rw [h i j x y hx hy]
  simp only [scaledPieces, PayoffPieces.toReal, Rat.cast_mul]
  ring

/-- The two signed cell programs use the physical affine branches of the put. -/
def PutRequest.signedPieces {I J : Type*} (q : PutRequest) (first last : Fixing)
    (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) (b : Bool) : PayoffPieces ℚ I J :=
  let k := q.normalizedStrike first last
  let pieces := if q.second then MarginalPieces.lastPut Q k else MarginalPieces.firstPut P k
  scaledPieces ((if b then -1 else 1) * q.weight first last) pieces.toPayoff

private noncomputable def PutRequest.signedValue (q : PutRequest) (first last : Fixing)
    (b : Bool) (x y : ℝ) : ℝ := (if b then -1 else 1) * q.payoff first last x y

private theorem PutRequest.compatible {n m : ℕ} (q : PutRequest) (first last : Fixing)
    (P : RationalCutGrid n) (Q : RationalCutGrid m)
    (hFirst : q.second = false → ∀ i, (P.cell i).verifyThreshold (q.normalizedStrike first last) = true)
    (hLast : q.second = true → ∀ j, (Q.cell j).verifyThreshold (q.normalizedStrike first last) = true)
    (b : Bool) : TransportProgram.Compatible P.partition Q.partition
      (q.signedPieces first last P.cell Q.cell b).toReal (q.signedValue first last b) := by
  change TransportProgram.Compatible P.partition Q.partition (q.signedPieces first last P.cell Q.cell b).toReal
    (fun x y => (if b then (-1 : ℝ) else 1) *
      ((q.weight first last : ℝ) * putPayoff (q.normalizedStrike first last : ℝ) (if q.second then y else x)))
  cases h : q.second
  · have hc := MarginalPieces.compatible_firstPut P.cell (q.normalizedStrike first last)
      P.partition Q.partition rfl (hFirst h)
    have he := compatible_scaledPieces P.partition Q.partition
      ((if b then -1 else 1) * q.weight first last)
      (MarginalPieces.firstPut (J := Fin (m + 1)) P.cell (q.normalizedStrike first last)).toPayoff _ hc
    cases b <;> simpa [PutRequest.signedPieces, h] using he
  · have hc := MarginalPieces.compatible_lastPut Q.cell (q.normalizedStrike first last)
      P.partition Q.partition rfl (hLast h)
    have he := compatible_scaledPieces P.partition Q.partition
      ((if b then -1 else 1) * q.weight first last)
      (MarginalPieces.lastPut (I := Fin (n + 1)) Q.cell (q.normalizedStrike first last)).toPayoff _ hc
    cases b <;> simpa [PutRequest.signedPieces, h] using he

/-- The signed difference program for one held-out put, before any quote is observed. -/
def putRequestProgram {I J : Type*} (first last : Fixing)
    (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) (q : PutRequest) (width : ℚ) :
    TransportProgram ℚ Bool Bool I J Quote Unit :=
  let base := outerMarket first last P Q (id : Bool → Bool) (signed (thresholdContract .autocall first last))
  { initialCell := P
    terminalCell := Q
    block := id
    quote := base.quote
    quoteBand := base.quoteBand
    payoff := base.payoff
    signal _ := q.signedPieces first last P Q
    signalBand _ := ⟨some (-width), some width⟩ }

/-- A dual for the put request bounds all physical prices when the two models can share a reply. -/
theorem putRequestProgram_bounds {n m : ℕ} (first last : Fixing) (P : RationalCutGrid n) (Q : RationalCutGrid m)
    (q : PutRequest) (width : ℚ)
    (hput1 : ∀ (i : Fin 11) j, (P.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true)
    (hput2 : ∀ (i : Fin 11) j, (Q.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true)
    (hp : ∀ h, (signed (thresholdContract .autocall first last) h).verifyPieces P.cell Q.cell = true)
    (hFirst : q.second = false → ∀ i, (P.cell i).verifyThreshold (q.normalizedStrike first last) = true)
    (hLast : q.second = true → ∀ j, (Q.cell j).verifyThreshold (q.normalizedStrike first last) = true)
    {certificate : UpperCertificate (TransportRows Bool Bool (Fin (n + 1)) (Fin (m + 1)) Quote Unit) ℚ}
    {bound : ℚ} (hcert : (putRequestProgram first last P.cell Q.cell q width).verifyTransportUpper certificate bound = true)
    (high low : Model first last) (hobs : |high.requestPrice q - low.requestPrice q| ≤ (width : ℝ)) :
    high.price - low.price ≤ (bound : ℝ) := by
  let T := putRequestProgram first last P.cell Q.cell q width
  let (k : ℕ) : MeasurableSpace (Fin k) := ⊤
  let (k : ℕ) : MeasurableSingletonClass (Fin k) := ⟨fun _ => trivial⟩
  let hh := high.canonical
  let hl := low.canonical
  let laws := fun b : Bool => if b then hl else hh
  let μ := fun h => (laws h).law
  let _ : ∀ h, IsProbabilityMeasure (μ h) := fun h => (laws h).probability
  let X := fun h => (laws h).initial
  let Y := fun h => (laws h).terminal
  let signal := fun (_ : Unit) => q.signedValue first last
  let payoff := fun h => (signed (thresholdContract .autocall first last) h).value
  have hquotes : ∀ r, TransportProgram.Compatible P.partition Q.partition (T.toReal.quote r).toPayoff
      (quotedPut first last r) := by
    rintro (i | j)
    · exact MarginalPieces.compatible_firstPut P.cell ((first.puts i).strike / first.forward)
        P.partition Q.partition rfl (hput1 i)
    · exact MarginalPieces.compatible_lastPut Q.cell ((last.puts j).strike / last.forward)
        P.partition Q.partition rfl (hput2 j)
  have hpayoff (h : Bool) : TransportProgram.Compatible P.partition Q.partition (T.toReal.payoff h) (payoff h) :=
    (signed (thresholdContract .autocall first last) h).compatible_of_verifyPieces
      P.cell Q.cell P.partition Q.partition rfl rfl (hp h)
  have hsignal (s : Unit) (h : Bool) :
      TransportProgram.Compatible P.partition Q.partition (T.toReal.signal s h) (signal s h) :=
    q.compatible first last P Q hFirst hLast h
  have hband (b : Bool) (r : Quote) : (T.toReal.quoteBand b r).Contains
      (∫ ω, quotedPut first last r (X b ω) (Y b ω) ∂μ b) := (laws b).put_quotes r
  have hmean (h : Bool) : ∫ ω, Y h ω ∂μ h = 1 := (laws h).terminal_mean
  have hμsignal (s : Unit) : (T.toReal.signalBand s).Contains
      (∑ h, ∫ ω, signal s h (X h ω) (Y h ω) ∂μ h) := by
    rw [Fintype.sum_bool]
    change (⟨some ((-width : ℚ) : ℝ), some (width : ℝ)⟩ : Interval ℝ).Contains
      ((∫ z, (-1 : ℝ) * q.payoff first last z.1 z.2 ∂hl.law) +
        ∫ z, (1 : ℝ) * q.payoff first last z.1 z.2 ∂hh.law)
    simp only [neg_one_mul, one_mul, integral_neg]
    rw [add_comm, ← sub_eq_add_neg]
    change ((-width : ℚ) : ℝ) ≤ high.requestPrice q - low.requestPrice q ∧
      high.requestPrice q - low.requestPrice q ≤ (width : ℝ)
    rw [Rat.cast_neg]
    exact abs_le.mp hobs
  have hphys := T.toReal.exists_feasible_of_laws P.partition Q.partition rfl rfl id μ X Y
    (fun h => (laws h).initial_measurable) (fun h => (laws h).terminal_measurable)
    (fun h => (laws h).initial_integrable) (fun h => (laws h).terminal_integrable)
    (fun h => (laws h).initial_nonnegative) (fun h => (laws h).terminal_nonnegative) hmean
    (fun h => (laws h).conditional_mean) (fun _ => ⟨rfl, rfl⟩) (quotedPut first last) signal payoff
    hquotes hsignal hpayoff hband hμsignal
  rw [TransportProgram.verifyTransportUpper_eq] at hcert
  have hu := T.verifyUpper_sound_for_laws hcert μ X Y payoff hphys
  rw [Fintype.sum_bool, add_comm] at hu
  change hh.price (thresholdContract .autocall first last) + hl.price ((thresholdContract .autocall first last).scale (-1)) ≤
    (bound : ℝ) at hu
  rw [FixingLaw.price_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg] at hu
  simpa [hh, hl, Model.canonical, Model.price] using hu

/-- Promised total width from the two adjacent known raw bid–ask spreads. -/
def assumedPutWidth (left right : PutQuote) : ℚ :=
  max (1 / 10) (5 / 8 * ((left.ask - left.bid) + (right.ask - right.bid))) / 4400

/-- Worst price difference across all market laws that can share a reply to the request. -/
noncomputable def requestDiameter (first last : Fixing) (q : PutRequest) (width : ℚ) : ℝ :=
  MarketInformation.worstDiameter (Set.univ : Set Unit) (fun _ => (width : ℝ))
    (fun m _ => Model.requestPrice (first := first) (last := last) m q) Model.price

/-- An admissible pair and a uniform outer bound bracket the worst diameter. -/
theorem requestDiameter_bracket {first last : Fixing} (q : PutRequest) (width lower upper : ℚ)
    (high low : Model first last) (hprice : high.price - low.price = (lower : ℝ))
    (hgap : |high.requestPrice q - low.requestPrice q| ≤ (width : ℝ))
    (hbound : ∀ p r : Model first last, |p.requestPrice q - r.requestPrice q| ≤ (width : ℝ) →
      p.price - r.price ≤ (upper : ℝ)) :
    requestDiameter first last q width ∈ Set.Icc (lower : ℝ) (upper : ℝ) := by
  let A := MarketInformation.pairDifferences (Set.univ : Set Unit) (fun _ => (width : ℝ))
    (fun m _ => Model.requestPrice (first := first) (last := last) m q) Model.price
  have hL : (lower : ℝ) ∈ A := ⟨high, low, fun _ _ => hgap, hprice⟩
  have hU : (upper : ℝ) ∈ upperBounds A := by
    rintro _ ⟨p, r, h, rfl⟩
    exact hbound p r (h () (Set.mem_univ _))
  exact ⟨le_csSup ⟨_, hU⟩ hL, csSup_le ⟨_, hL⟩ hU⟩

/-- Finite candidate bounds certify the regret of the frozen request. -/
theorem requestRegret_le {Choice : Type*} [Finite Choice] [Nonempty Choice]
    (diameter : Choice → ℝ) (lower : Choice → ℚ) (chosen : Choice) (upper tolerance : ℚ)
    (hupper : diameter chosen ≤ (upper : ℝ)) (hlower : ∀ c, (lower c : ℝ) ≤ diameter c)
    (hgap : ∀ c, upper - lower c ≤ tolerance) :
    diameter chosen - sInf (Set.range diameter) ≤ (tolerance : ℝ) := by
  let floor : Choice → ℝ := fun c => (lower c : ℝ)
  have hregret := MarketInformation.regret_le diameter floor chosen (upper : ℝ)
    hupper hlower (Set.finite_range floor).bddBelow
  have hmin : (upper : ℝ) - (tolerance : ℝ) ≤ sInf (Set.range floor) := by
    apply le_csInf (Set.range_nonempty floor)
    rintro _ ⟨c, rfl⟩
    have hc : (upper : ℝ) - floor c ≤ (tolerance : ℝ) := by
      change (upper : ℝ) - (lower c : ℝ) ≤ (tolerance : ℝ)
      exact_mod_cast hgap c
    linarith only [hc]
  linarith only [hregret, hmin]

end DufetelleMath.Examples.ArchivedSPXPrimal.Information
