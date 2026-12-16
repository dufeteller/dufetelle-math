import Examples.V13SyntheticScale.Program

open MeasureTheory ProbabilityTheory
open DufetelleMath.MathematicalFinance DufetelleMath.Probability DufetelleMath.Optimization

/-! Physical laws and certificate soundness for the synthetic benchmark. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.Examples.V13SyntheticScale

open DufetelleMath.MeasureTheory

def normalizedMarket (r : ℕ) : RationalTwoTimeMarket (QuoteIndex r) where
  payoff k x y := max (normalizedStrike r k.2-(if k.1 = 0 then x else y)) 0
  quote := normalizedBand

noncomputable def quotedValue {r : ℕ} (k : QuoteIndex r) (x y : ℝ) : ℝ :=
  DufetelleMath.MathematicalFinance.putPayoff (normalizedStrike r k.2 : ℝ)
    (if k.1 = 0 then x else y)

theorem cast_normalizedMarket_payoff {r : ℕ} (k : QuoteIndex r) (x y : ℚ) :
    ((normalizedMarket r).payoff k x y : ℝ) = quotedValue k x y := by
  by_cases h : k.1 = 0 <;>
    simp [h,normalizedMarket,quotedValue,DufetelleMath.MathematicalFinance.putPayoff]

/-- Two normalized physical market laws are compared under genuinely
equal date marginals, for the same synthetic set of put quotes. -/
structure MarketLaw (r : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  first : Ω → ℝ
  last : Ω → ℝ
  first_measurable : Measurable first
  last_measurable : Measurable last
  first_integrable : Integrable first law
  last_integrable : Integrable last law
  first_nonnegative : 0 ≤ᵐ[law] first
  last_nonnegative : 0 ≤ᵐ[law] last
  last_mean : (∫ ω, last ω ∂law) = 1
  conditional_mean : law[last | MeasurableSpace.comap first inferInstance] =ᵐ[law] first
  quotes : ∀ k : QuoteIndex r, (normalizedBand k).toReal.Contains
    (∫ ω, quotedValue k (first ω) (last ω) ∂law)

namespace MarketLaw

variable {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def SameMarginals (L R : MarketLaw r Ω) : Prop :=
  L.law.map L.first = R.law.map R.first ∧ L.law.map L.last = R.law.map R.last

noncomputable def autocallPrice (L : MarketLaw r Ω) : ℝ :=
  ∫ ω, autocall.value (L.first ω) (L.last ω) ∂L.law

end MarketLaw

/-- A checked exact upper certificate bounds the price difference on
the whole continuous quadrant, including at the recall and loss strikes. -/
theorem autocall_price_gap_le_of_upper (r : ℕ) (hr : r ≤ 3)
    {Ω : Type*} [MeasurableSpace Ω] (L R : MarketLaw r Ω) (hLR : L.SameMarginals R)
    (cert : UpperCertificate (OuterRow r) ℚ) (b : ℚ)
    (hcert : (outer r hr).verifyTransportUpper cert b = true) :
    L.autocallPrice-R.autocallPrice ≤ (b : ℝ) := by
  let T := outer r hr
  let laws := fun h : Bool => if h then R else L
  let (h : Bool) : IsProbabilityMeasure (laws h).law := (laws h).probability
  let (n : ℕ) : MeasurableSpace (Fin n) := ⊤
  let (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩
  have hq (k : QuoteIndex r) : TransportProgram.Compatible (firstGrid r).partition
      (lastGrid r hr).partition (T.toReal.quote k).toPayoff (quotedValue k) := by
    by_cases hd : k.1 = 0
    · rw [show quotedValue k = fun x _ => DufetelleMath.MathematicalFinance.putPayoff
          (normalizedStrike r k.2 : ℝ) x by ext x y; simp [quotedValue,hd]]
      simpa [T,outer,TransportProgram.toReal,hd] using
        MarginalPieces.compatible_firstPut (firstGrid r).cell (normalizedStrike r k.2)
          (firstGrid r).partition (lastGrid r hr).partition rfl
          (normalizedStrike_firstGrid_threshold r k.2)
    · rw [show quotedValue k = fun _ y => DufetelleMath.MathematicalFinance.putPayoff
          (normalizedStrike r k.2 : ℝ) y by ext x y; simp [quotedValue,hd]]
      simpa [T,outer,TransportProgram.toReal,hd] using
        MarginalPieces.compatible_lastPut (lastGrid r hr).cell (normalizedStrike r k.2)
          (firstGrid r).partition (lastGrid r hr).partition rfl
          (normalizedStrike_lastGrid_threshold r hr k.2)
  have hp (h : Bool) : TransportProgram.Compatible (firstGrid r).partition (lastGrid r hr).partition
      (T.toReal.payoff h) (signedAutocall h).value :=
    (signedAutocall h).compatible_of_verifyPieces _ _ _ _ rfl rfl (signedAutocall_verifyPieces r hr h)
  have hc (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact ⟨rfl,rfl⟩
    · exact ⟨hLR.1.symm,hLR.2.symm⟩
  obtain ⟨v,hv,he⟩ := T.toReal.exists_feasible_of_laws (firstGrid r).partition (lastGrid r hr).partition
    rfl rfl (fun _ => false) (fun h => (laws h).law) (fun h => (laws h).first)
    (fun h => (laws h).last) (fun h => (laws h).first_measurable) (fun h => (laws h).last_measurable)
    (fun h => (laws h).first_integrable) (fun h => (laws h).last_integrable)
    (fun h => (laws h).first_nonnegative) (fun h => (laws h).last_nonnegative)
    (fun h => (laws h).last_mean) (fun h => (laws h).conditional_mean) hc quotedValue
    (fun s => s.elim) (fun h => (signedAutocall h).value) hq (fun s => s.elim) hp
    (fun _ k => (laws false).quotes k) (fun s => s.elim)
  rw [← T.linearProblem_toReal] at hv he
  have hd := T.linearProblem.verifyUpper_sound_real
    ((T.verifyTransportUpper_eq cert b) ▸ hcert) hv
  rw [he] at hd
  have hd' : -R.autocallPrice + L.autocallPrice ≤ (b : ℝ) := by
    simpa [Fintype.sum_bool,laws,signedAutocall,ThresholdPayoff.value_scale,integral_const_mul,
      MarketLaw.autocallPrice,integral_neg] using hd
  linarith only [hd']

namespace RationalPathTree

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]
  {r : ℕ} (tree : DufetelleMath.MathematicalFinance.RationalPathTree I P)

/-- A sparse rational witness accepted by the ordinary market
verifier represents a physical normalized law of this benchmark. -/
noncomputable def benchmarkLaw (h : tree.verifyNormalizedMarket (normalizedMarket r) = true) :
    MarketLaw r (I × P) := by
  let ht := (tree.admissible_of_verifyNormalizedMarket h).1
  let μ := ht.1.toMeasure
  have hn := tree.normalized_of_verifyNormalizedMarket h
  refine {
    law := μ
    probability := inferInstance
    first := fun p => (tree.initial p.1 : ℝ)
    last := fun p => (tree.terminal p.2 : ℝ)
    first_measurable := measurable_of_finite _
    last_measurable := measurable_of_finite _
    first_integrable := Integrable.of_finite
    last_integrable := Integrable.of_finite
    first_nonnegative := hn.1.mono fun _ hp => hp.1
    last_nonnegative := hn.1.mono fun _ hp => hp.2
    last_mean := hn.2.2
    conditional_mean := ?_
    quotes := ?_ }
  · let X := fun p : I × P => (tree.initial p.1 : ℝ)
    let Y := fun p : I × P => (tree.terminal p.2 : ℝ)
    let mΩ : MeasurableSpace (I × P) := inferInstance
    let m := MeasurableSpace.comap (Prod.fst : I × P → I) inferInstance
    let mX := MeasurableSpace.comap X inferInstance
    have hf : Measurable[mΩ] (Prod.fst : I × P → I) := measurable_fst
    have hm : m ≤ mΩ := hf.comap_le
    have hmX : mX ≤ m := ((measurable_of_finite (fun i : I => (tree.initial i : ℝ))).comp
      (comap_measurable Prod.fst)).comap_le
    have hX : StronglyMeasurable[mX] X := (comap_measurable X).stronglyMeasurable
    change μ[Y | mX] =ᵐ[μ] X
    have he : μ[Y | m] =ᵐ[μ] X := RationalTwoTimeLaw.conditionalMean ht
    exact (condExp_condExp_of_le (μ := μ) (f := Y) hmX hm).symm.trans
      ((condExp_congr_ae he).trans
        (condExp_of_stronglyMeasurable (hmX.trans hm) hX Integrable.of_finite).eventuallyEq)
  · intro k
    simp_rw [← cast_normalizedMarket_payoff]
    rw [show (∫ p : I × P, ((normalizedMarket r).payoff k (tree.initial p.1)
          (tree.terminal p.2) : ℝ) ∂μ) =
        (RationalTwoTimeMarket.price tree.toTree ((normalizedMarket r).payoff k) : ℝ)
      from RationalTwoTimeMarket.integral_eq_price ht _,
      Interval.contains_toReal_cast]
    exact (tree.admissible_of_verifyNormalizedMarket h).2 k

/-- Pricing on the represented law uses exactly the contractual
threshold values checked in the path table. -/
theorem benchmarkLaw_autocallPrice
    (h : tree.verifyNormalizedMarket (normalizedMarket r) = true) :
    (benchmarkLaw tree h).autocallPrice = (tree.price autocall.valueRat : ℝ) := by
  let ht := (tree.admissible_of_verifyNormalizedMarket h).1
  change (∫ p : I × P, autocall.value (tree.initial p.1 : ℝ)
    (tree.terminal p.2 : ℝ) ∂ht.1.toMeasure) = _
  simp_rw [← autocall.cast_valueRat]
  have hi := RationalTwoTimeMarket.integral_eq_price ht autocall.valueRat
  rw [tree.price_toTree] at hi
  exact hi

/-- Accepted witnesses realize a lower bound with common physical
marginals and with each model satisfying all normalized market bands. -/
theorem exists_benchmarkLaw_price_gap_ge
    {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (other : DufetelleMath.MathematicalFinance.RationalPathTree I P)
    (terminalGrid : T → ℚ) (label otherLabel : P → T)
    (h : tree.verifyNormalizedMarket (normalizedMarket r) = true)
    (ho : other.verifyNormalizedMarket (normalizedMarket r) = true)
    (hc : tree.verifyCommonMarginals other terminalGrid label otherLabel = true)
    (b : ℚ) (hb : b ≤ tree.price autocall.valueRat-other.price autocall.valueRat) :
    ∃ L R : MarketLaw r (I × P), L.SameMarginals R ∧
      (b : ℝ) ≤ L.autocallPrice-R.autocallPrice := by
  refine ⟨benchmarkLaw tree h,benchmarkLaw other ho,?_,?_⟩
  · exact tree.verifyCommonMarginals_sound other (tree.verify_of_verifyNormalizedMarket h)
      (other.verify_of_verifyNormalizedMarket ho) hc
  · rw [benchmarkLaw_autocallPrice,benchmarkLaw_autocallPrice]
    exact_mod_cast hb

end RationalPathTree

end DufetelleMath.Examples.V13SyntheticScale
