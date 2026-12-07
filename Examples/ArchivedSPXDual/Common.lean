import Examples.ArchivedSPXPrimal.Common
import Foundations.MeasureTheory.RationalCutGrid
import DufetelleMath.MathematicalFinance.TransportPutPieces

/-! The two historical contracts, as exact threshold programs for the continuous outer LP. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal

open _root_.MeasureTheory
open scoped BigOperators

open DufetelleMath.MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization

private def memoryBelowCall (a : ℚ) (first last : Fixing) : ThresholdPayoff :=
  let accrued := (3 / 100) * first.discount * a
  let plain := accrued + last.discount
  let plusCoupon := accrued + last.discount * (1 + (3 / 100) * (2 - a))
  .terminalAtLeast (4180 / last.forward)
    (.terminalAtLeast (3960 / last.forward)
      (.affine accrued (last.discount * last.forward / 4400)) (.affine plain 0))
    (.affine plusCoupon 0)

/-- Source payoff with its point values at barrier equality. -/
def thresholdContract (book : Book) (first last : Fixing) : ThresholdPayoff :=
  let call := 4400 / first.forward
  match book with
  | .autocall =>
    .initialAtLeast call
      (.terminalAtLeast (3960 / last.forward)
        (.affine 0 (last.discount * last.forward / 4400)) (.affine ((27 / 25) * last.discount) 0))
      (.affine ((26 / 25) * first.discount) 0)
  | .memory =>
    .initialAtLeast call
      (.initialAtLeast (4180 / first.forward) (memoryBelowCall 0 first last)
        (memoryBelowCall 1 first last))
      (.affine ((103 / 100) * first.discount) 0)


/-- The compiler and the primal replay use the same discounted contractual payoff. -/
theorem thresholdContract_valueRat (book : Book) (first last : Fixing)
    (hf : 0 < first.forward) (hl : 0 < last.forward) (x y : ℚ) :
    (thresholdContract book first last).valueRat x y = payoff book first last x y := by
  have hc : 4400 / first.forward ≤ x ↔ 4400 ≤ first.forward * x := by
    rw [div_le_iff₀ hf, mul_comm x]
  have hm : 4180 / first.forward ≤ x ↔ 4180 ≤ first.forward * x := by
    rw [div_le_iff₀ hf, mul_comm x]
  have hb : 3960 / last.forward ≤ y ↔ 3960 ≤ last.forward * y := by
    rw [div_le_iff₀ hl, mul_comm y]
  have ht : 4180 / last.forward ≤ y ↔ 4180 ≤ last.forward * y := by
    rw [div_le_iff₀ hl, mul_comm y]
  cases book <;> by_cases hcall : 4400 ≤ first.forward * x
  · simp [thresholdContract, payoff, ThresholdPayoff.valueRat, hc, hcall]
  · by_cases hbarr : 3960 ≤ last.forward * y
    · simp [thresholdContract, payoff, ThresholdPayoff.valueRat, hc, hb, hcall, hbarr]
    · simp [thresholdContract, payoff, ThresholdPayoff.valueRat, hc, hb, hcall, hbarr]
      ring
  · simp [thresholdContract, payoff, ThresholdPayoff.valueRat, hc, hcall]
  · by_cases he : 4180 ≤ first.forward * x <;> by_cases hy : 4180 ≤ last.forward * y
    · have hby : 3960 ≤ last.forward * y := (by norm_num : (3960 : ℚ) ≤ 4180).trans hy
      simp [thresholdContract, memoryBelowCall, payoff, ThresholdPayoff.valueRat,
        hc, hm, ht, hcall, he, hy, hby]
    · by_cases hby : 3960 ≤ last.forward * y <;>
        simp [thresholdContract, memoryBelowCall, payoff, ThresholdPayoff.valueRat,
          hc, hm, hb, ht, hcall, he, hy, hby]; ring
    · have hby : 3960 ≤ last.forward * y := (by norm_num : (3960 : ℚ) ≤ 4180).trans hy
      simp [thresholdContract, memoryBelowCall, payoff, ThresholdPayoff.valueRat,
        hc, hm, ht, hcall, he, hy, hby]
    · by_cases hby : 3960 ≤ last.forward * y <;>
        simp [thresholdContract, memoryBelowCall, payoff, ThresholdPayoff.valueRat,
          hc, hm, hb, ht, hcall, he, hy, hby]; ring

abbrev Quote := Fin 11 ⊕ Fin 11

/-- The historical LP for one or two signs, with the original normalized quotations. -/
def outerMarket {B H I J : Type*} (first last : Fixing) (P : I → HalfOpenCell ℚ)
    (Q : J → HalfOpenCell ℚ) (block : H → B) (payout : H → ThresholdPayoff) :
    TransportProgram ℚ B H I J Quote Empty where
  initialCell := P
  terminalCell := Q
  block := block
  quote
    | .inl i => MarginalPieces.firstPut P ((first.puts i).strike / first.forward)
    | .inr j => MarginalPieces.lastPut Q ((last.puts j).strike / last.forward)
  quoteBand _ := (market first last).quote
  signal s _ := s.elim
  signalBand s := s.elim
  payoff h := (payout h).pieces P Q

/-- Real vanilla payoff under the normalization of the archived forward. -/
noncomputable def quotedPut (first last : Fixing) : Quote → ℝ → ℝ → ℝ
  | .inl i, x, _ => putPayoff (((first.puts i).strike / first.forward : ℚ) : ℝ) x
  | .inr j, _, y => putPayoff (((last.puts j).strike / last.forward : ℚ) : ℝ) y

/-- Certificate acceptance on the exact outer matrix yields a bound on all normalized
physical martingale laws for the given signed payoffs and common-marginal links. -/
theorem outerMarket_bound {B H Ω : Type*} {n m : ℕ}
    [Fintype B] [Fintype H] [DecidableEq B] [DecidableEq H] [MeasurableSpace Ω]
    (first last : Fixing) (P : RationalCutGrid n) (Q : RationalCutGrid m)
    (block : H → B) (payout : H → ThresholdPayoff)
    (rep : B → H) (μ : H → Measure Ω) [∀ h, IsProbabilityMeasure (μ h)] (X Y : H → Ω → ℝ)
    (hx : ∀ h, Measurable (X h)) (hy : ∀ h, Measurable (Y h))
    (hiX : ∀ h, Integrable (X h) (μ h)) (hiY : ∀ h, Integrable (Y h) (μ h))
    (hnX : ∀ h, 0 ≤ᵐ[μ h] X h) (hnY : ∀ h, 0 ≤ᵐ[μ h] Y h)
    (hmean : ∀ h, ∫ ω, Y h ω ∂μ h = 1)
    (hM : ∀ h, (μ h)[Y h | MeasurableSpace.comap (X h) inferInstance] =ᵐ[μ h] X h)
    (hcommon : ∀ h, let k := rep (block h)
      (μ h).map (X h) = (μ k).map (X k) ∧ (μ h).map (Y h) = (μ k).map (Y k))
    (hput1 : ∀ (i : Fin 11) j, (P.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true)
    (hput2 : ∀ (i : Fin 11) j, (Q.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true)
    (hp : ∀ h, (payout h).verifyPieces P.cell Q.cell = true)
    (hband : ∀ b q, let h := rep b
      ((market first last).quote q).toReal.Contains (∫ ω, quotedPut first last q (X h ω) (Y h ω) ∂μ h))
    {certificate : UpperCertificate (TransportRows B H (Fin (n + 1)) (Fin (m + 1)) Quote Empty) ℚ}
    {bound : ℚ}
    (hcert : (outerMarket first last P.cell Q.cell block payout).verifyTransportUpper certificate bound = true) :
    (∑ h, ∫ ω, (payout h).value (X h ω) (Y h ω) ∂μ h) ≤ (bound : ℝ) := by
  let T := outerMarket first last P.cell Q.cell block payout
  let (n : ℕ) : MeasurableSpace (Fin n) := ⊤
  let (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩
  have hquotes : ∀ q, TransportProgram.Compatible P.partition Q.partition
      (T.toReal.quote q).toPayoff (quotedPut first last q) := by
    intro q
    cases q with
    | inl i =>
      exact MarginalPieces.compatible_firstPut P.cell ((first.puts i).strike / first.forward)
        P.partition Q.partition rfl (hput1 i)
    | inr i =>
      exact MarginalPieces.compatible_lastPut Q.cell ((last.puts i).strike / last.forward)
        P.partition Q.partition rfl (hput2 i)
  have hpayouts (h : H) :
      TransportProgram.Compatible P.partition Q.partition (T.toReal.payoff h) (payout h).value :=
    (payout h).compatible_of_verifyPieces P.cell Q.cell P.partition Q.partition rfl rfl (hp h)
  obtain ⟨v, hv, he⟩ := T.toReal.exists_feasible_of_laws P.partition Q.partition rfl rfl rep μ X Y
    hx hy hiX hiY hnX hnY hmean hM hcommon (quotedPut first last) (fun s => s.elim)
    (fun h => (payout h).value) hquotes (fun s => s.elim) hpayouts hband (fun s => s.elim)
  rw [← T.linearProblem_toReal] at hv he
  rw [← he]
  rw [TransportProgram.verifyTransportUpper_eq] at hcert
  exact T.linearProblem.verifyUpper_sound_real hcert hv

/-- A physical market law with normalized forwards and all twenty-two put quotes. -/
structure FixingLaw (first last : Fixing) (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  initial : Ω → ℝ
  terminal : Ω → ℝ
  initial_measurable : Measurable initial
  terminal_measurable : Measurable terminal
  initial_integrable : Integrable initial law
  terminal_integrable : Integrable terminal law
  initial_nonnegative : 0 ≤ᵐ[law] initial
  terminal_nonnegative : 0 ≤ᵐ[law] terminal
  terminal_mean : ∫ ω, terminal ω ∂law = 1
  conditional_mean : law[terminal | MeasurableSpace.comap initial inferInstance] =ᵐ[law] initial
  put_quotes : ∀ q, ((market first last).quote q).toReal.Contains
    (∫ ω, quotedPut first last q (initial ω) (terminal ω) ∂law)

namespace FixingLaw

variable {first last : Fixing} {Ω : Type*} [MeasurableSpace Ω]

/-- Equality of the physical price marginal measures at both fixings. -/
def SameMarginals (a b : FixingLaw first last Ω) : Prop :=
  a.law.map a.initial = b.law.map b.initial ∧ a.law.map a.terminal = b.law.map b.terminal

theorem SameMarginals.refl (a : FixingLaw first last Ω) : a.SameMarginals a := ⟨rfl, rfl⟩

theorem SameMarginals.symm {a b : FixingLaw first last Ω} (h : a.SameMarginals b) :
    b.SameMarginals a := ⟨h.1.symm, h.2.symm⟩

/-- Discounted expected payoff under the physical market law. -/
noncomputable def price (a : FixingLaw first last Ω) (p : ThresholdPayoff) : ℝ :=
  ∫ ω, p.value (a.initial ω) (a.terminal ω) ∂a.law

@[simp] theorem price_scale (a : FixingLaw first last Ω) (p : ThresholdPayoff) (s : ℚ) :
    a.price (p.scale s) = (s : ℝ) * a.price p := by
  simp [price, ThresholdPayoff.value_scale, integral_const_mul]

end FixingLaw

/-- Apply an accepted historical certificate to physical market laws. -/
theorem outerMarket_bounds_laws {B H Ω : Type*} {n m : ℕ}
    [Fintype B] [Fintype H] [DecidableEq B] [DecidableEq H] [MeasurableSpace Ω]
    (first last : Fixing) (P : RationalCutGrid n) (Q : RationalCutGrid m)
    (block : H → B) (payout : H → ThresholdPayoff) (rep : B → H) (laws : H → FixingLaw first last Ω)
    (hcommon : ∀ h, (laws h).SameMarginals (laws (rep (block h))))
    (hput1 : ∀ (i : Fin 11) j, (P.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true)
    (hput2 : ∀ (i : Fin 11) j, (Q.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true)
    (hp : ∀ h, (payout h).verifyPieces P.cell Q.cell = true)
    {certificate : UpperCertificate (TransportRows B H (Fin (n + 1)) (Fin (m + 1)) Quote Empty) ℚ}
    {bound : ℚ}
    (hcert : (outerMarket first last P.cell Q.cell block payout).verifyTransportUpper certificate bound = true) :
    (∑ h, (laws h).price (payout h)) ≤ (bound : ℝ) := by
  let (h : H) : IsProbabilityMeasure (laws h).law := (laws h).probability
  exact outerMarket_bound first last P Q block payout rep (fun h => (laws h).law)
    (fun h => (laws h).initial) (fun h => (laws h).terminal)
    (fun h => (laws h).initial_measurable) (fun h => (laws h).terminal_measurable)
    (fun h => (laws h).initial_integrable) (fun h => (laws h).terminal_integrable)
    (fun h => (laws h).initial_nonnegative) (fun h => (laws h).terminal_nonnegative)
    (fun h => (laws h).terminal_mean) (fun h => (laws h).conditional_mean)
    hcommon hput1 hput2 hp (fun b => (laws (rep b)).put_quotes) hcert

end DufetelleMath.Examples.ArchivedSPXPrimal
