import DufetelleMath.MathematicalFinance.RationalTwoTimeMarket

/-! Exact market verification over the listed paths of a finite rational martingale. -/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability DufetelleMath.Optimization

/-- A path carries its initial label, terminal value and unconditional mass.
Different paths may reach the same terminal value. -/
structure RationalPathTree (I P : Type*) where
  initial : I → ℚ
  node : P → I
  terminal : P → ℚ
  mass : P → ℚ

namespace RationalPathTree

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
  (tree : RationalPathTree I P)

/-- Add the zero entries needed to view the paths as the existing two-time table. -/
def toTree : RationalTwoTimeLaw I P where
  initial := tree.initial
  terminal := tree.terminal
  mass ip := if tree.node ip.2 = ip.1 then tree.mass ip.2 else 0

/-- Exact payoff integral over the listed paths. -/
def price (payoff : ℚ → ℚ → ℚ) : ℚ :=
  ∑ p, tree.mass p * payoff (tree.initial (tree.node p)) (tree.terminal p)

/-- The weighted conditional equation, expressed as zero expected increment per row. -/
def verify : Bool :=
  verifyRationalLaw tree.mass &&
    decide (∀ i : I, ∑ p, (if tree.node p = i then
      tree.mass p * (tree.terminal p - tree.initial i) else 0 : ℚ) = 0)

private theorem sum_table (f : I → P → ℚ) :
    ∑ ip : I × P, tree.toTree.mass ip * f ip.1 ip.2 =
      ∑ p, tree.mass p * f (tree.node p) p := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (tree.node p)]
  · simp [toTree]
  · intro i _ hi
    simp [toTree, Ne.symm hi]
  · simp

theorem price_toTree (payoff : ℚ → ℚ → ℚ) :
    RationalTwoTimeMarket.price tree.toTree payoff = tree.price payoff :=
  tree.sum_table fun i p => payoff (tree.initial i) (tree.terminal p)

theorem isMartingale_of_verify (h : tree.verify = true) : tree.toTree.IsMartingale := by
  obtain ⟨hl, hm⟩ := Bool.and_eq_true_iff.mp h
  have hlaw := (verifyRationalLaw_eq_true _).mp hl
  have hrow : ∀ i : I, ∑ p, (if tree.node p = i then
      tree.mass p * (tree.terminal p - tree.initial i) else 0 : ℚ) = 0 := of_decide_eq_true hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ip
    exact ite_nonneg (hlaw.1 ip.2) le_rfl
  · have hs := tree.sum_table (fun _ _ => 1)
    simpa [hlaw.2] using hs
  · intro i
    have hc (p : P) : (if tree.node p = i then tree.mass p * (tree.terminal p - tree.initial i) else 0) =
        tree.toTree.mass (i, p) * tree.terminal p - tree.toTree.mass (i, p) * tree.initial i := by
      by_cases hi : tree.node p = i <;> simp [toTree, hi, mul_sub]
    have hi := hrow i
    change (∑ p, tree.toTree.mass (i, p) * tree.terminal p) =
      (∑ p, tree.toTree.mass (i, p)) * tree.initial i
    simpa only [hc, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] using hi

variable {K : Type*} [Fintype K]

/-- Verify a normalized nonnegative two-fixing market law over its path table. -/
def verifyNormalizedMarket (market : RationalTwoTimeMarket K) : Bool :=
  tree.verify && decide ((∀ p, 0 ≤ tree.initial (tree.node p) ∧ 0 ≤ tree.terminal p) ∧
    tree.price (fun x _ => x) = 1 ∧
    ∀ k, (market.quote k).Contains (tree.price (market.payoff k)))

theorem admissible_of_verifyNormalizedMarket {market : RationalTwoTimeMarket K}
    (h : tree.verifyNormalizedMarket market = true) : market.Admissible tree.toTree := by
  obtain ⟨hm, hk⟩ := Bool.and_eq_true_iff.mp h
  have hcheck : (∀ p, 0 ≤ tree.initial (tree.node p) ∧ 0 ≤ tree.terminal p) ∧
      tree.price (fun x _ => x) = 1 ∧
      ∀ k, (market.quote k).Contains (tree.price (market.payoff k)) := of_decide_eq_true hk
  exact ⟨tree.isMartingale_of_verify hm, fun k => by rw [tree.price_toTree]; exact hcheck.2.2 k⟩

/-- Verification of the sparse path witness proves the price under the represented
Mathlib martingale, together with all genuine market quote constraints. -/
theorem verifyNormalizedMarket_sound [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace P] [MeasurableSingletonClass P] {market : RationalTwoTimeMarket K}
    (h : tree.verifyNormalizedMarket market = true) (payoff : ℚ → ℚ → ℚ) :
    ∃ hLaw : IsRationalLaw tree.toTree.mass,
      Martingale tree.toTree.process RationalTwoTimeLaw.filtration hLaw.toMeasure ∧
      (∀ k, (market.quote k).toReal.Contains
        (∫ ip : I × P, (market.payoff k (tree.initial ip.1) (tree.terminal ip.2) : ℝ)
          ∂hLaw.toMeasure)) ∧
      (∫ ip : I × P, (payoff (tree.initial ip.1) (tree.terminal ip.2) : ℝ)
        ∂hLaw.toMeasure) = (tree.price payoff : ℝ) := by
  have ht := tree.admissible_of_verifyNormalizedMarket h
  refine ⟨ht.1.1, RationalTwoTimeLaw.martingale ht.1, fun k => ?_, ?_⟩
  · change (market.quote k).toReal.Contains
      (∫ ip : I × P, (market.payoff k (tree.toTree.initial ip.1) (tree.toTree.terminal ip.2) : ℝ)
        ∂ht.1.1.toMeasure)
    rw [RationalTwoTimeMarket.integral_eq_price ht.1, Interval.contains_toReal_cast]
    exact ht.2 k
  · change (∫ ip : I × P, (payoff (tree.toTree.initial ip.1) (tree.toTree.terminal ip.2) : ℝ)
      ∂ht.1.1.toMeasure) = _
    rw [RationalTwoTimeMarket.integral_eq_price ht.1, tree.price_toTree]

/-- Recover the path probability and row martingale check from a successful market check. -/
theorem verify_of_verifyNormalizedMarket {market : RationalTwoTimeMarket K}
    (h : tree.verifyNormalizedMarket market = true) : tree.verify = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- The arithmetic normalization check makes both fixing values nonnegative almost surely
and their two real expectations equal to one. -/
theorem normalized_of_verifyNormalizedMarket [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace P] [MeasurableSingletonClass P] {market : RationalTwoTimeMarket K}
    (h : tree.verifyNormalizedMarket market = true) :
    let law := (tree.admissible_of_verifyNormalizedMarket h).1.1.toMeasure
    (∀ᵐ ip : I × P ∂law, 0 ≤ (tree.initial ip.1 : ℝ) ∧ 0 ≤ (tree.terminal ip.2 : ℝ)) ∧
    (∫ ip : I × P, (tree.initial ip.1 : ℝ) ∂law) = 1 ∧
    (∫ ip : I × P, (tree.terminal ip.2 : ℝ) ∂law) = 1 := by
  let hm := (tree.admissible_of_verifyNormalizedMarket h).1
  let law := hm.1
  have hc : (∀ p, 0 ≤ tree.initial (tree.node p) ∧ 0 ≤ tree.terminal p) ∧
      tree.price (fun x _ => x) = 1 ∧
      ∀ k, (market.quote k).Contains (tree.price (market.payoff k)) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hfirst : (∫ ip : I × P, (tree.initial ip.1 : ℝ) ∂law.toMeasure) = 1 := by
    have he := RationalTwoTimeMarket.integral_eq_price hm (fun x _ => x)
    rw [tree.price_toTree, hc.2.1, Rat.cast_one] at he
    exact he
  refine ⟨?_, hfirst, ?_⟩
  · rw [ae_iff_of_countable]
    intro ip hmass
    rw [IsRationalLaw.toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsRationalLaw.toPMF_apply] at hmass
    have hnode : tree.node ip.2 = ip.1 := by
      by_contra hn
      simp [RationalPathTree.toTree, hn] at hmass
    have hnon := hc.1 ip.2
    rw [hnode] at hnon
    exact ⟨by exact_mod_cast hnon.1, by exact_mod_cast hnon.2⟩
  · calc
      _ = ∫ ip : I × P, (law.toMeasure[(fun ip => (tree.terminal ip.2 : ℝ)) |
            MeasurableSpace.comap Prod.fst inferInstance]) ip ∂law.toMeasure :=
        (integral_condExp measurable_fst.comap_le).symm
      _ = _ := (integral_congr_ae (RationalTwoTimeLaw.conditionalMean hm)).trans hfirst

/-- The probability of each observed initial label, computed over listed paths. -/
def initialMass (i : I) : ℚ := ∑ p, if tree.node p = i then tree.mass p else 0

omit [Fintype I] in
theorem initialMass_toTree (i : I) : tree.toTree.initialMass i = tree.initialMass i := rfl

omit [Fintype P] in
theorem terminalMass_toTree (p : P) : tree.toTree.terminalMass p = tree.mass p := by
  simp [RationalTwoTimeLaw.terminalMass, toTree]

private theorem isRationalLaw_of_verify (h : tree.verify = true) : IsRationalLaw tree.mass :=
  (verifyRationalLaw_eq_true _).mp (Bool.and_eq_true_iff.mp h).1

section TerminalLaw

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace P] [MeasurableSingletonClass P]

private theorem map_snd_toPathMeasure (h : tree.verify = true) :
    (tree.isMartingale_of_verify h).1.toMeasure.map (Prod.snd : I × P → P) =
      (tree.isRationalLaw_of_verify h).toMeasure := by
  classical
  have he : mapRationalMass tree.toTree.mass (Prod.snd : I × P → P) = tree.mass := by
    rw [tree.toTree.mapMass_snd]
    exact funext tree.terminalMass_toTree
  let hLaw := (tree.isMartingale_of_verify h).1
  rw [hLaw.map_toMeasure Prod.snd]
  exact (hLaw.mapMass Prod.snd).toMeasure_congr (tree.isRationalLaw_of_verify h) he

end TerminalLaw

variable {Q T : Type*} [Fintype Q] [Fintype T] [DecidableEq T]
  (other : RationalPathTree I Q)

/-- For two path lists, check the common initial coordinates and both marginal mass vectors.
Terminal labels refer to a single grid of physical terminal values. -/
def verifyCommonMarginals (terminalGrid : T → ℚ) (label : P → T) (otherLabel : Q → T) : Bool :=
  decide ((∀ i, tree.initial i = other.initial i ∧ tree.initialMass i = other.initialMass i) ∧
    (∀ p, tree.terminal p = terminalGrid (label p)) ∧
    (∀ q, other.terminal q = terminalGrid (otherLabel q)) ∧
    ∀ j, mapRationalMass tree.mass label j = mapRationalMass other.mass otherLabel j)

/-- Matching the sparse marginal vectors gives equality of the physical marginal measures. -/
theorem verifyCommonMarginals_sound [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace P] [MeasurableSingletonClass P] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    {terminalGrid : T → ℚ} {label : P → T} {otherLabel : Q → T}
    (ht : tree.verify = true) (ho : other.verify = true)
    (hc : tree.verifyCommonMarginals other terminalGrid label otherLabel = true) :
    let left := (tree.isMartingale_of_verify ht).1.toMeasure
    let right := (other.isMartingale_of_verify ho).1.toMeasure
    left.map (fun ip : I × P => (tree.initial ip.1 : ℝ)) =
      right.map (fun iq : I × Q => (other.initial iq.1 : ℝ)) ∧
    left.map (fun ip : I × P => (tree.terminal ip.2 : ℝ)) =
      right.map (fun iq : I × Q => (other.terminal iq.2 : ℝ)) := by
  have hcheck : (∀ i, tree.initial i = other.initial i ∧ tree.initialMass i = other.initialMass i) ∧
    (∀ p, tree.terminal p = terminalGrid (label p)) ∧
    (∀ q, other.terminal q = terminalGrid (otherLabel q)) ∧
    ∀ j, mapRationalMass tree.mass label j = mapRationalMass other.mass otherLabel j :=
    of_decide_eq_true hc
  let htl := (tree.isMartingale_of_verify ht).1
  let hol := (other.isMartingale_of_verify ho).1
  constructor
  · have hcoords : tree.initial = other.initial := funext fun i => (hcheck.1 i).1
    have hm : mapRationalMass tree.toTree.mass (Prod.fst : I × P → I) =
        mapRationalMass other.toTree.mass (Prod.fst : I × Q → I) := by
      rw [tree.toTree.mapMass_fst, other.toTree.mapMass_fst]
      exact funext fun i => (hcheck.1 i).2
    rw [hcoords]
    let f : I → ℝ := fun i => other.initial i
    change htl.toMeasure.map (f ∘ Prod.fst) = hol.toMeasure.map (f ∘ Prod.fst)
    rw [← Measure.map_map (measurable_of_finite f) measurable_fst,
      ← Measure.map_map (measurable_of_finite f) measurable_fst,
      htl.map_toMeasure Prod.fst, hol.map_toMeasure Prod.fst,
      (htl.mapMass Prod.fst).toMeasure_congr (hol.mapMass Prod.fst) hm]
  · let f : T → ℝ := fun i => terminalGrid i
    have h₁ : tree.terminal = terminalGrid ∘ label := funext hcheck.2.1
    have h₂ : other.terminal = terminalGrid ∘ otherLabel := funext hcheck.2.2.1
    rw [h₁, h₂]
    change htl.toMeasure.map ((f ∘ label) ∘ Prod.snd) =
      hol.toMeasure.map ((f ∘ otherLabel) ∘ Prod.snd)
    rw [← Measure.map_map (measurable_of_finite (f ∘ label)) measurable_snd,
      ← Measure.map_map (measurable_of_finite (f ∘ otherLabel)) measurable_snd,
      tree.map_snd_toPathMeasure ht, other.map_snd_toPathMeasure ho,
      ← Measure.map_map (measurable_of_finite f) (measurable_of_finite label),
      ← Measure.map_map (measurable_of_finite f) (measurable_of_finite otherLabel),
      (tree.isRationalLaw_of_verify ht).map_toMeasure label,
      (other.isRationalLaw_of_verify ho).map_toMeasure otherLabel,
      ((tree.isRationalLaw_of_verify ht).mapMass label).toMeasure_congr
        ((other.isRationalLaw_of_verify ho).mapMass otherLabel) (funext hcheck.2.2.2)]

end RationalPathTree

end DufetelleMath.MathematicalFinance
