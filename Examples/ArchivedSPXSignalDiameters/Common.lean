import DufetelleMath.MathematicalFinance.MarketInformation
import Examples.ArchivedSPXReplies.Common
import Examples.ArchivedSPXRibbons.CanonicalFixingLaw

/-! Outer certificate for a diameter with independently quoted SPX models. -/

open Set MeasureTheory
open scoped BigOperators

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information

open MathematicalFinance Optimization DufetelleMath.MeasureTheory

def signed (p : ThresholdPayoff) (b : Bool) : ThresholdPayoff := if b then p.scale (-1) else p

/-- Independent market blocks for the two laws, with bilateral differences of leg prices. -/
def signalProgram {I J S : Type*} (first last : Fixing) (P : I → HalfOpenCell ℚ)
    (Q : J → HalfOpenCell ℚ) (leg : S → Fin 3) (width : ℚ) : TransportProgram ℚ Bool Bool I J Quote S :=
  let base := outerMarket first last P Q (id : Bool → Bool)
    (signed (thresholdContract .autocall first last))
  { initialCell := P
    terminalCell := Q
    block := id
    quote := base.quote
    quoteBand := base.quoteBand
    payoff := base.payoff
    signal s h := (signed (signalContract first last (leg s)) h).pieces P Q
    signalBand _ := ⟨some (-width), some width⟩ }

/-- Executable threshold checks suffice to interpret the dual on every physical market law. -/
theorem signalProgram_bounds {S : Type*} [Fintype S] {n m : ℕ}
    (first last : Fixing) (P : RationalCutGrid n) (Q : RationalCutGrid m) (leg : S → Fin 3) (width : ℚ)
    (hput1 : ∀ (i : Fin 11) j, (P.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true)
    (hput2 : ∀ (i : Fin 11) j, (Q.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true)
    (hp : ∀ h, (signed (thresholdContract .autocall first last) h).verifyPieces P.cell Q.cell = true)
    (hs : ∀ s h, (signed (signalContract first last (leg s)) h).verifyPieces P.cell Q.cell = true)
    {certificate : UpperCertificate (TransportRows Bool Bool (Fin (n + 1)) (Fin (m + 1)) Quote S) ℚ}
    {bound : ℚ} (hcert : (signalProgram first last P.cell Q.cell leg width).verifyTransportUpper certificate bound = true)
    (high low : Model first last)
    (hobs : ∀ s, |high.signal (leg s) - low.signal (leg s)| ≤ (width : ℝ)) :
    high.price - low.price ≤ (bound : ℝ) := by
  let T := signalProgram first last P.cell Q.cell leg width
  let (k : ℕ) : MeasurableSpace (Fin k) := ⊤
  let (k : ℕ) : MeasurableSingletonClass (Fin k) := ⟨fun _ => trivial⟩
  let hh := @FixingLaw.canonical first last high.Ω high.measurableSpace high.model
  let hl := @FixingLaw.canonical first last low.Ω low.measurableSpace low.model
  let laws := fun b : Bool => if b then hl else hh
  let μ := fun h => (laws h).law
  let _ : ∀ h, IsProbabilityMeasure (μ h) := fun h => (laws h).probability
  let X := fun h => (laws h).initial
  let Y := fun h => (laws h).terminal
  let signal := fun s h => (signed (signalContract first last (leg s)) h).value
  let payoff := fun h => (signed (thresholdContract .autocall first last) h).value
  have hquotes : ∀ q, TransportProgram.Compatible P.partition Q.partition (T.toReal.quote q).toPayoff
      (quotedPut first last q) := by
    rintro (i | j)
    · exact MarginalPieces.compatible_firstPut P.cell ((first.puts i).strike / first.forward)
        P.partition Q.partition rfl (hput1 i)
    · exact MarginalPieces.compatible_lastPut Q.cell ((last.puts j).strike / last.forward)
        P.partition Q.partition rfl (hput2 j)
  have hpayoff (h : Bool) : TransportProgram.Compatible P.partition Q.partition (T.toReal.payoff h) (payoff h) :=
    (signed (thresholdContract .autocall first last) h).compatible_of_verifyPieces
      P.cell Q.cell P.partition Q.partition rfl rfl (hp h)
  have hsignal (s : S) (h : Bool) :
      TransportProgram.Compatible P.partition Q.partition (T.toReal.signal s h) (signal s h) :=
    (signed (signalContract first last (leg s)) h).compatible_of_verifyPieces
      P.cell Q.cell P.partition Q.partition rfl rfl (hs s h)
  have hband (b : Bool) (q : Quote) : (T.toReal.quoteBand b q).Contains
      (∫ ω, quotedPut first last q (X b ω) (Y b ω) ∂μ b) := (laws b).put_quotes q
  have hmean (h : Bool) : ∫ ω, Y h ω ∂μ h = 1 := (laws h).terminal_mean
  have hμsignal (s : S) : (T.toReal.signalBand s).Contains
      (∑ h, ∫ ω, signal s h (X h ω) (Y h ω) ∂μ h) := by
    rw [Fintype.sum_bool]
    change (⟨some ((-width : ℚ) : ℝ), some (width : ℝ)⟩ : Interval ℝ).Contains
      (hl.price ((signalContract first last (leg s)).scale (-1)) + hh.price (signalContract first last (leg s)))
    rw [add_comm (hl.price _)]
    simp only [FixingLaw.price_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg]
    have he := abs_le.mp (hobs s)
    simpa [hh, hl, Model.signal, Interval.Contains] using he
  have hphys := T.toReal.exists_feasible_of_laws P.partition Q.partition rfl rfl id μ X Y
    (fun h => (laws h).initial_measurable) (fun h => (laws h).terminal_measurable)
    (fun h => (laws h).initial_integrable) (fun h => (laws h).terminal_integrable)
    (fun h => (laws h).initial_nonnegative) (fun h => (laws h).terminal_nonnegative) hmean
    (fun h => (laws h).conditional_mean) (fun h => ⟨rfl, rfl⟩) (quotedPut first last) signal payoff
    hquotes hsignal hpayoff hband hμsignal
  rw [TransportProgram.verifyTransportUpper_eq] at hcert
  have hu := T.verifyUpper_sound_for_laws hcert μ X Y payoff hphys
  rw [Fintype.sum_bool, add_comm] at hu
  change hh.price (thresholdContract .autocall first last) + hl.price ((thresholdContract .autocall first last).scale (-1)) ≤
    (bound : ℝ) at hu
  rw [FixingLaw.price_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg] at hu
  simpa [hh, hl, Model.price] using hu

/-- Worst physical price difference allowed by a nominated subset of the three legs. -/
noncomputable def legDiameter (first last : Fixing) (queries : Set (Fin 3)) (width : ℚ) : ℝ :=
  MarketInformation.worstDiameter queries (fun _ => (width : ℝ))
    (@Model.signal first last) (@Model.price first last)

/-- The upper cost of the same outer certificate and its actual market witness
bracket the worst diameter over all physical laws satisfying those leg widths. -/
theorem diameter_bracket {first last : Fixing} {S : Type*} (leg : S → Fin 3) (width : ℚ)
    (lower upper : ℚ) (high low : Model first last)
    (hprice : high.price - low.price = (lower : ℝ)) (hleg : ∀ s, |high.signal (leg s) - low.signal (leg s)| ≤ (width : ℝ))
    (hbound : ∀ p q : Model first last, (∀ s, |p.signal (leg s) - q.signal (leg s)| ≤ (width : ℝ)) →
      p.price - q.price ≤ (upper : ℝ)) :
    legDiameter first last (range leg) width ∈ Icc (lower : ℝ) (upper : ℝ) := by
  let A := MarketInformation.pairDifferences (range leg) (fun _ => (width : ℝ))
    (@Model.signal first last) (@Model.price first last)
  have hL : (lower : ℝ) ∈ A := ⟨high, low, fun i hi => by
    obtain ⟨s, hs⟩ := hi
    rw [← hs]
    exact hleg s, hprice⟩
  have hU : (upper : ℝ) ∈ upperBounds A := by
    rintro _ ⟨p, q, hs, rfl⟩
    exact hbound p q (fun s => hs _ (mem_range_self s))
  exact ⟨le_csSup ⟨_, hU⟩ hL, csSup_le ⟨_, hL⟩ hU⟩

end DufetelleMath.Examples.ArchivedSPXPrimal.Information
