import DufetelleMath.MathematicalFinance.ThresholdPayoffIntegral
import DufetelleMath.MathematicalFinance.AdaptiveQuoteLowerBound
import Examples.ArchivedSPXDual.PhysicalWitness
import Mathlib.Data.Fin.VecNotation

/-! Physical SPX models and the three observable contributions of the autocall. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information

open MathematicalFinance Optimization Probability

/-- The three contribution contracts, in the order recall, coupon, loss. -/
def signalContract (first last : Fixing) : Fin 3 → ThresholdPayoff :=
  ![.initialAtLeast (4400 / first.forward) (.affine 0 0)
        (.affine ((26 / 25) * first.discount - last.discount) 0),
    .initialAtLeast (4400 / first.forward)
      (.terminalAtLeast (3960 / last.forward) (.affine 0 0) (.affine ((2 / 25) * last.discount) 0))
      (.affine 0 0),
    .initialAtLeast (4400 / first.forward)
      (.terminalAtLeast (3960 / last.forward)
        (.affine last.discount (-(last.discount * last.forward / 4400))) (.affine 0 0))
      (.affine 0 0)]

/-- The repayment contract is the discounted base plus recall and coupon minus loss. -/
theorem payoff_eq_signal_contracts (first last : Fixing) (x y : ℝ) :
    (thresholdContract .autocall first last).value x y = (last.discount : ℝ) +
      (signalContract first last 0).value x y + (signalContract first last 1).value x y -
      (signalContract first last 2).value x y := by
  by_cases hx : (4400 : ℝ) / (first.forward : ℝ) ≤ x <;>
    by_cases hy : (3960 : ℝ) / (last.forward : ℝ) ≤ y <;>
    simp [thresholdContract, signalContract, ThresholdPayoff.value, hx, hy]
  all_goals ring

/-- One normalized market law, allowing any real probability base. -/
structure Model (first last : Fixing) where
  Ω : Type
  measurableSpace : MeasurableSpace Ω
  model : @FixingLaw first last Ω measurableSpace

variable {first last : Fixing}

noncomputable def Model.price (μ : Model first last) : ℝ :=
  @FixingLaw.price first last μ.Ω μ.measurableSpace μ.model (thresholdContract .autocall first last)

noncomputable def Model.signal (μ : Model first last) (i : Fin 3) : ℝ :=
  @FixingLaw.price first last μ.Ω μ.measurableSpace μ.model (signalContract first last i)

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Read an accepted path witness as a genuine model in the policy theorem. -/
noncomputable def modelOfTree (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) : Model first last :=
  ⟨I × P, inferInstance, FixingLaw.ofPathTree tree h⟩

private theorem modelOfTree_payoff (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) (p : ThresholdPayoff) :
    (FixingLaw.ofPathTree tree h).price p = (tree.price p.valueRat : ℝ) := by
  let ht := tree.admissible_of_verifyNormalizedMarket h
  change (∫ ip : I × P, p.value (tree.initial ip.1 : ℝ) (tree.terminal ip.2 : ℝ) ∂ht.1.1.toMeasure) = _
  simp_rw [← ThresholdPayoff.cast_valueRat]
  exact (RationalTwoTimeMarket.integral_eq_price ht.1 p.valueRat).trans
    (congrArg (fun q : ℚ => (q : ℝ)) (tree.price_toTree p.valueRat))

theorem modelOfTree_price (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) :
    (modelOfTree tree h).price = (tree.price (thresholdContract .autocall first last).valueRat : ℝ) :=
  modelOfTree_payoff tree h _

theorem modelOfTree_signal (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) (i : Fin 3) :
    (modelOfTree tree h).signal i = (tree.price (signalContract first last i).valueRat : ℝ) :=
  modelOfTree_payoff tree h _

/-- The full adverse reply supplies an exact center and a total width of five basis points. -/
noncomputable def commonReply (center : Fin 3 → ℚ) (i : Fin 3) : ℝ × ℝ :=
  (((center i - 1 / 4000 : ℚ) : ℝ), ((center i + 1 / 4000 : ℚ) : ℝ))

/-- Exact rational signal-band test used by the archive. -/
def InReply (center value : ℚ) : Prop := center - 1 / 4000 ≤ value ∧ value ≤ center + 1 / 4000

instance (center value : ℚ) : Decidable (InReply center value) :=
  inferInstanceAs (Decidable (center - 1 / 4000 ≤ value ∧ value ≤ center + 1 / 4000))

theorem modelOfTree_in_reply (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) (center : Fin 3 → ℚ) (i : Fin 3)
    (hband : InReply (center i) (tree.price (signalContract first last i).valueRat)) :
    (modelOfTree tree h).signal i ∈ Icc (commonReply center i).1 (commonReply center i).2 := by
  rw [modelOfTree_signal]
  change ((center i - 1 / 4000 : ℚ) : ℝ) ≤ (tree.price (signalContract first last i).valueRat : ℝ) ∧
    (tree.price (signalContract first last i).valueRat : ℝ) ≤ ((center i + 1 / 4000 : ℚ) : ℝ)
  exact ⟨by exact_mod_cast hband.1, by exact_mod_cast hband.2⟩

theorem cast_price_gap (a b : ℚ) (h : (1 / 500 : ℚ) < a - b) : (1 / 500 : ℝ) < (a : ℝ) - (b : ℝ) := by
  have hc : ((1 / 500 : ℚ) : ℝ) < ((a - b : ℚ) : ℝ) := Rat.cast_lt.mpr h
  have hw : ((1 / 500 : ℚ) : ℝ) = 1 / 500 := by norm_num
  rwa [hw, Rat.cast_sub] at hc

/-- Witnesses for all three omissions are sufficient for every request set of size two. -/
theorem two_requests_fail (center : Fin 3 → ℚ) (anchor : Model first last)
    (hcenter : ∀ i, anchor.signal i = (center i : ℝ))
    (low high : Fin 3 → Model first last)
    (hcovered : ∀ omitted i, i ≠ omitted →
      (low omitted).signal i ∈ Icc (commonReply center i).1 (commonReply center i).2 ∧
      (high omitted).signal i ∈ Icc (commonReply center i).1 (commonReply center i).2)
    (hsep : ∀ i, (1 / 500 : ℝ) < (high i).price - (low i).price)
    (policy : QuotePolicy (Fin 3) 2) :
    ¬ policy.Guarantees (fun _ => 1 / 2000) (@Model.signal first last) (@Model.price first last) (1 / 1000) := by
  have h := QuotePolicy.not_guarantees_of_common_box (Model := Model first last)
    (fun _ => 1 / 2000) Model.signal Model.price (1 / 500) (commonReply center) (by decide)
    (⟨anchor, fun i => by
      refine ⟨?_, ?_⟩
      · simp [commonReply]
        ring_nf
        exact le_rfl
      · rw [hcenter]
        constructor <;> simp [commonReply]⟩)
    (fun A hA => by
      have hn : (Finset.univ \ A).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA]
        decide)
      obtain ⟨j, hj⟩ := hn
      refine ⟨low j, high j, fun i hi => hcovered j i ?_, ?_⟩
      · intro he
        subst i
        exact (Finset.mem_sdiff.mp hj).2 hi
      · rw [abs_sub_comm, abs_of_pos ((by norm_num : (0 : ℝ) < 1 / 500).trans (hsep j))]
        exact hsep j) policy
  simpa only [show (1 / 500 : ℝ) / 2 = 1 / 1000 by norm_num] using h

omit [Fintype I] [DecidableEq I] [Fintype P]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P] in
/-- The expected discounted payout is recovered from the three signal prices. -/
theorem Model.price_decompose (μ : Model first last) :
    μ.price = (last.discount : ℝ) + μ.signal 0 + μ.signal 1 - μ.signal 2 := by
  let _ : MeasurableSpace μ.Ω := μ.measurableSpace
  let _ : IsProbabilityMeasure μ.model.law := μ.model.probability
  let R (ω : μ.Ω) := (signalContract first last 0).value (μ.model.initial ω) (μ.model.terminal ω)
  let C (ω : μ.Ω) := (signalContract first last 1).value (μ.model.initial ω) (μ.model.terminal ω)
  let P (ω : μ.Ω) := (signalContract first last 2).value (μ.model.initial ω) (μ.model.terminal ω)
  have hi (j : Fin 3) := ThresholdPayoff.integrable_value μ.model.initial_measurable
    μ.model.terminal_measurable μ.model.terminal_integrable (signalContract first last j)
  have hR : Integrable R μ.model.law := hi 0
  have hC : Integrable C μ.model.law := hi 1
  have hP : Integrable P μ.model.law := hi 2
  have hb : Integrable (fun _ : μ.Ω => (last.discount : ℝ)) μ.model.law := integrable_const _
  calc
    μ.price = ∫ ω, ((last.discount : ℝ) + R ω + C ω - P ω) ∂μ.model.law :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        payoff_eq_signal_contracts first last (μ.model.initial ω) (μ.model.terminal ω))
    _ = _ := by
      have hs := integral_sub ((hb.add hR).add hC) hP
      have ha := integral_add (hb.add hR) hC
      have ha' := integral_add hb hR
      simp only [Pi.add_apply] at hs ha
      rw [hs, ha, ha', integral_const, probReal_univ, one_smul]
      rfl

private noncomputable def replyMidpoint (a : ℝ × ℝ) : ℝ := (a.1 + a.2) / 2

/-- Ask for each contribution and mark the replicating sum of their midpoints. -/
noncomputable def threeQuotePolicy (last : Fixing) : QuotePolicy (Fin 3) 3 :=
  .request 0 fun a => .request 1 fun b => .request 2 fun c =>
    .stop ((last.discount : ℝ) + replyMidpoint a + replyMidpoint b - replyMidpoint c)

/-- Quote spreads of at most five basis points guarantee a mark within
seven and a half basis points after all three requests. -/
theorem three_requests_suffice (first last : Fixing) :
    (threeQuotePolicy last).Guarantees (fun _ => 1 / 2000) (@Model.signal first last)
      (@Model.price first last) (3 / 4000) := by
  intro reply model h
  have he (j : Fin 3) : |model.signal j - replyMidpoint (reply j)| ≤ 1 / 4000 := by
    have hi : j ∈ (threeQuotePolicy last).transcript reply := by
      change j ∈ ([0, 1, 2] : List (Fin 3))
      fin_cases j <;> decide
    have ⟨hb, hl, hr⟩ := h j hi
    unfold replyMidpoint
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change |model.price - ((last.discount : ℝ) + replyMidpoint (reply 0) + replyMidpoint (reply 1) -
    replyMidpoint (reply 2))| ≤ 3 / 4000
  rw [model.price_decompose]
  have hr : (last.discount : ℝ) + model.signal 0 + model.signal 1 - model.signal 2 -
      ((last.discount : ℝ) + replyMidpoint (reply 0) + replyMidpoint (reply 1) - replyMidpoint (reply 2)) =
      (model.signal 0 - replyMidpoint (reply 0)) + (model.signal 1 - replyMidpoint (reply 1)) +
        -(model.signal 2 - replyMidpoint (reply 2)) := by ring
  rw [hr]
  calc
    _ ≤ |(model.signal 0 - replyMidpoint (reply 0)) + (model.signal 1 - replyMidpoint (reply 1))| +
        |-(model.signal 2 - replyMidpoint (reply 2))| := abs_add_le _ _
    _ ≤ 3 / 4000 := by
      rw [abs_neg]
      linarith [abs_add_le (model.signal 0 - replyMidpoint (reply 0)) (model.signal 1 - replyMidpoint (reply 1)),
        he 0, he 1, he 2]

end DufetelleMath.Examples.ArchivedSPXPrimal.Information
