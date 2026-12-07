import Foundations.Probability.RationalFiniteLaw
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FinCases

/-!
# Rational laws at two times

A table stores joint masses, not transitions. The martingale equations
are weighted row identities, including rows of mass zero. The
probabilistic interpretation uses a genuine finite measure, with the
first node observed at the initial time.
-/

open scoped BigOperators

namespace DufetelleMath.Probability

open MeasureTheory

/-- Node values and joint masses for a two-time process. -/
structure RationalTwoTimeLaw (I J : Type*) where
  initial : I → ℚ
  terminal : J → ℚ
  mass : I × J → ℚ

namespace RationalTwoTimeLaw

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Mass of each initial node. -/
def initialMass (tree : RationalTwoTimeLaw I J) (i : I) : ℚ :=
  ∑ j, tree.mass (i, j)

/-- Mass of each terminal node. -/
def terminalMass (tree : RationalTwoTimeLaw I J) (j : J) : ℚ :=
  ∑ i, tree.mass (i, j)

/-- Normalization and the weighted conditional-mean equations. -/
def IsMartingale (tree : RationalTwoTimeLaw I J) : Prop :=
  IsRationalLaw tree.mass ∧
  ∀ i, (∑ j, tree.mass (i, j) * tree.terminal j) = tree.initialMass i * tree.initial i

/-- Check the probability and weighted martingale equations exactly. -/
def verify (tree : RationalTwoTimeLaw I J) : Bool :=
  verifyRationalLaw tree.mass &&
    decide (∀ i, (∑ j, tree.mass (i, j) * tree.terminal j) =
      tree.initialMass i * tree.initial i)

@[simp] theorem verify_eq_true (tree : RationalTwoTimeLaw I J) :
    tree.verify = true ↔ tree.IsMartingale := by
  simp [verify, IsMartingale]

/-- Agreement of both node coordinates and both marginal mass vectors on a common grid. -/
def CommonMarginals (left right : RationalTwoTimeLaw I J) : Prop :=
  (∀ i, left.initial i = right.initial i ∧ left.initialMass i = right.initialMass i) ∧
  (∀ j, left.terminal j = right.terminal j ∧ left.terminalMass j = right.terminalMass j)

/-- Exact common-marginal test on a common grid. -/
def verifyCommonMarginals (left right : RationalTwoTimeLaw I J) : Bool :=
  decide ((∀ i, left.initial i = right.initial i ∧ left.initialMass i = right.initialMass i) ∧
    (∀ j, left.terminal j = right.terminal j ∧ left.terminalMass j = right.terminalMass j))

@[simp] theorem verifyCommonMarginals_eq_true (left right : RationalTwoTimeLaw I J) :
    left.verifyCommonMarginals right = true ↔ left.CommonMarginals right := by
  simp [verifyCommonMarginals, CommonMarginals]

theorem mapMass_fst [DecidableEq I] (tree : RationalTwoTimeLaw I J) :
    mapRationalMass tree.mass Prod.fst = tree.initialMass := by
  funext i
  simp only [mapRationalMass, Finset.sum_filter, Fintype.sum_prod_type, initialMass]
  calc
    _ = ∑ n : I, if n = i then ∑ j, tree.mass (i, j) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n = i
      · subst n
        simp
      · simp [hn]
    _ = _ := by simp

theorem mapMass_snd [DecidableEq J] (tree : RationalTwoTimeLaw I J) :
    mapRationalMass tree.mass Prod.snd = tree.terminalMass := by
  funext j
  simp only [mapRationalMass, Finset.sum_filter, Fintype.sum_prod_type_right, terminalMass]
  calc
    _ = ∑ n : J, if n = j then ∑ i, tree.mass (i, j) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n = j
      · subst n
        simp
      · simp [hn]
    _ = _ := by simp

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Common node masses and values imply equality of the two physical marginal measures. -/
theorem marginal_measures_eq_of_common {left right : RationalTwoTimeLaw I J}
    (hl : IsRationalLaw left.mass) (hr : IsRationalLaw right.mass)
    (hc : left.CommonMarginals right) :
    hl.toMeasure.map (fun ω : I × J => (left.initial ω.1 : ℝ)) =
      hr.toMeasure.map (fun ω : I × J => (right.initial ω.1 : ℝ)) ∧
    hl.toMeasure.map (fun ω : I × J => (left.terminal ω.2 : ℝ)) =
      hr.toMeasure.map (fun ω : I × J => (right.terminal ω.2 : ℝ)) := by
  classical
  have hfirst : left.initial = right.initial := funext fun i => (hc.1 i).1
  have hlast : left.terminal = right.terminal := funext fun j => (hc.2 j).1
  have hmfirst : mapRationalMass left.mass Prod.fst = mapRationalMass right.mass Prod.fst := by
    rw [left.mapMass_fst, right.mapMass_fst]
    exact funext fun i => (hc.1 i).2
  have hmlast : mapRationalMass left.mass Prod.snd = mapRationalMass right.mass Prod.snd := by
    rw [left.mapMass_snd, right.mapMass_snd]
    exact funext fun j => (hc.2 j).2
  constructor
  · rw [hfirst]
    let f : I → ℝ := fun i => right.initial i
    change hl.toMeasure.map (f ∘ Prod.fst) = hr.toMeasure.map (f ∘ Prod.fst)
    rw [← Measure.map_map (measurable_of_finite f) measurable_fst,
      ← Measure.map_map (measurable_of_finite f) measurable_fst,
      hl.map_toMeasure Prod.fst, hr.map_toMeasure Prod.fst,
      (hl.mapMass Prod.fst).toMeasure_congr (hr.mapMass Prod.fst) hmfirst]
  · rw [hlast]
    let f : J → ℝ := fun j => right.terminal j
    change hl.toMeasure.map (f ∘ Prod.snd) = hr.toMeasure.map (f ∘ Prod.snd)
    rw [← Measure.map_map (measurable_of_finite f) measurable_snd,
      ← Measure.map_map (measurable_of_finite f) measurable_snd,
      hl.map_toMeasure Prod.snd, hr.map_toMeasure Prod.snd,
      (hl.mapMass Prod.snd).toMeasure_congr (hr.mapMass Prod.snd) hmlast]

/-- The state process with the two fixing observations as time indices. -/
def process (tree : RationalTwoTimeLaw I J) (t : Fin 2) (ω : I × J) : ℝ :=
  if t = 0 then (tree.initial ω.1 : ℝ) else (tree.terminal ω.2 : ℝ)

/-- The first node is observed initially and the entire pair at the second time. -/
def filtration : Filtration (Fin 2) (inferInstance : MeasurableSpace (I × J)) where
  seq t := if t = 0 then MeasurableSpace.comap Prod.fst inferInstance else inferInstance
  mono' := by
    intro s t hst
    by_cases ht : t = 0
    · have hs : s = 0 := le_antisymm (ht ▸ hst) (Fin.zero_le s)
      simp [ht, hs]
    · simp [ht]
      split
      · exact measurable_fst.comap_le
      · rfl
  le' t := by
    split
    · exact measurable_fst.comap_le
    · rfl

/-- The conditional expectation under the finite probability measure is
the first node value. In particular, zero-mass rows need no division. -/
theorem conditionalMean {tree : RationalTwoTimeLaw I J} (h : tree.IsMartingale) :
    h.1.toMeasure[(fun ω => (tree.terminal ω.2 : ℝ)) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[h.1.toMeasure]
      fun ω => (tree.initial ω.1 : ℝ) := by
  classical
  have hm : MeasurableSpace.comap (Prod.fst : I × J → I) inferInstance ≤
      (inferInstance : MeasurableSpace (I × J)) := measurable_fst.comap_le
  have hX : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : I × J → I) inferInstance]
      (fun ω : I × J => (tree.initial ω.1 : ℝ)) :=
    ((measurable_of_finite (fun i => (tree.initial i : ℝ))).comp
      (comap_measurable Prod.fst)).stronglyMeasurable
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm .of_finite
    (fun s _ _ => Integrable.integrableOn .of_finite) ?_ hX.aestronglyMeasurable
  intro s hs _
  have hsfull : MeasurableSet s := hm s hs
  obtain ⟨a, _, rfl⟩ := hs
  rw [← integral_indicator hsfull, ← integral_indicator hsfull,
    h.1.integral_eq_sum, h.1.integral_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ a
  · have hrow := h.2 i
    unfold initialMass at hrow
    simp only [Set.mem_preimage, hi, Set.indicator_of_mem, ← Finset.sum_mul]
    exact_mod_cast hrow.symm
  · simp [Set.indicator_of_notMem, hi]

/-- An arithmetic witness yields a Mathlib martingale, relative to the
filtration that observes the first node and then the full pair. -/
theorem martingale {tree : RationalTwoTimeLaw I J} (h : tree.IsMartingale) :
    Martingale tree.process filtration h.1.toMeasure := by
  have hadapted : StronglyAdapted (filtration (I := I) (J := J)) tree.process := by
    intro t
    fin_cases t
    · change StronglyMeasurable[MeasurableSpace.comap (Prod.fst : I × J → I) inferInstance]
        (fun ω : I × J => (tree.initial ω.1 : ℝ))
      exact ((measurable_of_finite (fun i => (tree.initial i : ℝ))).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    · change StronglyMeasurable (fun ω : I × J => (tree.terminal ω.2 : ℝ))
      exact (measurable_of_finite _).stronglyMeasurable
  refine ⟨hadapted, ?_⟩
  intro s t hst
  fin_cases s <;> fin_cases t
  · exact (condExp_of_stronglyMeasurable (Filtration.le _ _) (hadapted 0) .of_finite).eventuallyEq
  · exact tree.conditionalMean h
  · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hst |>.elim
  · exact (condExp_of_stronglyMeasurable (Filtration.le _ _) (hadapted 1) .of_finite).eventuallyEq

end RationalTwoTimeLaw

end DufetelleMath.Probability
