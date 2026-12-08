import DufetelleMath.MathematicalFinance.OneFixingRFQCertificate

/-! Certified regret for request selection by reusable pairs of market laws. -/

open Set

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability DufetelleMath.MeasureTheory
open MarketInformation (witnessScale)
open RationalOneFixingMarket (putRat)

/-- The signed-price gap and candidate put gaps cached for one pair of laws. -/
structure TerminalWitnessGap (J : Type*) where
  target : ℚ
  signal : J → ℚ

/-- Project to common-admissible laws using the largest symmetric mixing factor. -/
def TerminalWitnessGap.lower {J : Type*} (g : TerminalWitnessGap J) (queries : Finset J)
    (width : J → ℚ) : ℚ := witnessScale queries width g.signal * g.target

/-- A finite family of reusable physical witness pairs with a common capacity. -/
structure TerminalWitnessPool (T N : Type*) [Fintype N] where
  high : T → RationalAtomicLaw N
  low : T → RationalAtomicLaw N

namespace TerminalWitnessPool

variable {T N K J U V W I : Type*} [Fintype T] [Fintype N] [Fintype K] [Fintype J] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype W] [Fintype I]
  (pool : TerminalWitnessPool T N) (market : RationalOneFixingMarket K)

/-- Audit all rows in the witness pool against the same physical market. -/
def verify : Bool := decide (∀ i, market.verifyLaw (pool.high i) = true ∧ market.verifyLaw (pool.low i) = true)

/-- The exact sufficient statistics for replaying a physical pair. -/
def gaps (book : RationalTerminalPayoff U V W) (strike : J → ℚ) (t : T) : TerminalWitnessGap J where
  target := |(pool.high t).expectation book.valueRat - (pool.low t).expectation book.valueRat|
  signal j := |(pool.high t).expectation (putRat (strike j)) - (pool.low t).expectation (putRat (strike j))|

/-- Check each cached statistic against the original finite laws, once for every witness. -/
def verifyGaps (book : RationalTerminalPayoff U V W) (strike : J → ℚ)
    (cache : T → TerminalWitnessGap J) : Bool :=
  decide (∀ t, (cache t).target = (pool.gaps book strike t).target ∧
    ∀ j, (cache t).signal j = (pool.gaps book strike t).signal j)

/-- Each competing request subset receives a designated lower witness from the pool. -/
def verifyRegret (cache : T → TerminalWitnessGap J) (pick : Finset J → T) (budget : ℕ)
    (width : J → ℚ) (bound tolerance : ℚ) : Bool :=
  decide (∀ queries ∈ (Finset.univ : Finset J).powersetCard budget,
    bound - tolerance ≤ (cache (pick queries)).lower queries width)

/-- Every checked witness has the right common market, and every competing
request set has a lower certificate within the nominated tolerance. -/
theorem regret_sound (book : RationalTerminalPayoff U V W) (chosen : Finset J) (strike width : J → ℚ)
    (hwidth : ∀ j, 0 ≤ width j) (cells : I → HalfOpenCell ℚ) (P : HalfOpenPartition I)
    (hP : P.cell = (fun i => (cells i).toReal)) (seed : market.toReal.Law)
    (certificate : TerminalDiameterHedge K J)
    (hcert : certificate.verify market book chosen strike cells = true)
    (hpool : pool.verify market = true) (cache : T → TerminalWitnessGap J) (pick : Finset J → T)
    (hcache : pool.verifyGaps book strike cache = true) {tolerance : ℚ}
    (hregret : verifyRegret cache pick chosen.card width (certificate.bound market width) tolerance = true) :
    market.requestDiameter book chosen strike width -
      sInf ((fun q => market.requestDiameter book q strike width) '' {q : Finset J | q.card = chosen.card}) ≤ (tolerance : ℝ) := by
  have hu := certificate.verify_sound market book chosen strike width (fun j _ => hwidth j) cells P hP seed hcert
  have hrows : ∀ i, market.verifyLaw (pool.high i) = true ∧ market.verifyLaw (pool.low i) = true :=
    of_decide_eq_true hpool
  let best := (fun q => market.requestDiameter book q strike width) '' {q : Finset J | q.card = chosen.card}
  have hn : best.Nonempty := ⟨_, chosen, rfl, rfl⟩
  have hl : (certificate.bound market width : ℝ) - (tolerance : ℝ) ≤ sInf best := by
    apply le_csInf hn
    rintro _ ⟨q, hq, rfl⟩
    have hchecks : ∀ queries ∈ (Finset.univ : Finset J).powersetCard chosen.card,
        certificate.bound market width - tolerance ≤ (cache (pick queries)).lower queries width :=
      of_decide_eq_true hregret
    let t := pick q
    have ht := hchecks q (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq⟩)
    have he : ∀ i, (cache i).target = (pool.gaps book strike i).target ∧
        ∀ j, (cache i).signal j = (pool.gaps book strike i).signal j := of_decide_eq_true hcache
    have hcache_eq : cache t = pool.gaps book strike t := by
      cases ha : cache t
      cases hb : pool.gaps book strike t
      have ht' := he t
      rw [ha, hb] at ht'
      simp only at ht'
      congr 1
      · exact ht'.1
      · exact funext ht'.2
    change certificate.bound market width - tolerance ≤ (cache t).lower q width at ht
    rw [hcache_eq] at ht
    change certificate.bound market width - tolerance ≤
      RationalOneFixingMarket.witnessLower book q strike width (pool.high t) (pool.low t) at ht
    have hw := market.witnessLower_sound book q strike width (fun j _ => hwidth j) (pool.high t) (pool.low t)
      (hrows t).1 (hrows t).2
    have hc : ((certificate.bound market width - tolerance : ℚ) : ℝ) ≤ _ := Rat.cast_le.mpr ht
    rw [Rat.cast_sub] at hc
    exact hc.trans hw
  change market.requestDiameter book chosen strike width - sInf best ≤ _
  linarith

end TerminalWitnessPool

end DufetelleMath.MathematicalFinance
