import DufetelleMath.MathematicalFinance.OneFixingClosedProgram
import DufetelleMath.MathematicalFinance.RationalShiftedAtoms

/-! Rational physical witnesses for the one-fixing approximation. -/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingClosedProgram

open DufetelleMath.MeasureTheory DufetelleMath.Probability OneFixingOuterColumns

variable {I K S J : Type*} [Fintype I] [Fintype K] [Fintype S] [Fintype J]
  (D : OneFixingClosedProgram I K S)

local notation "Columns" => I ⊕ (I × Bool)

/-- The anchor is supported on rational points with rational masses, and its
reserved point is specified by its exact rational coordinate. -/
structure RationalAnchor (a : D.Anchor) (J : Type*) [Fintype J] where
  data : RationalAtomicLaw J
  measure_eq : data.toMeasure = (a.law.val : Measure ℝ)
  reserve : ℚ
  reserve_eq : (reserve : ℝ) = a.reserve

omit [Fintype K] [Fintype S] in
private theorem correctedMix_is_rational (a : D.Anchor) (aq : D.RationalAnchor a J)
    (cells : I → HalfOpenCell ℚ) (hc : D.partition.cell = fun i => (cells i).toReal)
    (w : Columns → ℚ) (hw : D.Feasible (fun c => (w c : ℝ)))
    (t δ : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ law : RationalAtomicLaw (Columns ⊕ J), law.toMeasure =
      OneFixingMarket.correctedAnchorMix (shiftedLaw D.partition hw.2.1 (δ : ℝ))
        a.law.val a.reserve (t : ℝ)
        (∑ c, excessMoment D.partition (fun j => (w j : ℝ)) c)
        (shiftError D.partition (fun j => (w j : ℝ)) (δ : ℝ)) := by
  obtain ⟨seed, hseed⟩ := exists_rational_shiftedLaw D.partition cells hc w hw.2.1 δ
  obtain ⟨gap, hgap⟩ := exists_rational_excessMoment D.partition cells hc w
  obtain ⟨err, herr⟩ := exists_rational_shiftError D.partition cells hc w δ
  let dest : ℚ := aq.reserve + ((1 - t) * (gap - err)) / (t * aq.data.atomMass aq.reserve)
  have hdest : (dest : ℝ) = OneFixingMarket.correctedAnchorDestination
      (a.law.val : Measure ℝ) a.reserve (t : ℝ)
      (∑ c, excessMoment D.partition (fun j => (w j : ℝ)) c)
      (shiftError D.partition (fun j => (w j : ℝ)) (δ : ℝ)) := by
    unfold dest OneFixingMarket.correctedAnchorDestination
    push_cast
    rw [← aq.data.measureReal_singleton, hgap, herr, aq.measure_eq, aq.reserve_eq]
  refine ⟨seed.mix (aq.data.relocate aq.reserve dest) t ht ht1, ?_⟩
  rw [seed.toMeasure_mix, hseed, aq.data.toMeasure_relocate, aq.measure_eq, aq.reserve_eq, hdest]
  rfl

/-- Two rational closed vectors can be approached by laws with both rational
weights and rational atom coordinates, with all restrictions met exactly. -/
theorem exists_rational_physicalPair_close (a : D.Anchor) (aq : D.RationalAnchor a J)
    (cells : I → HalfOpenCell ℚ) (hc : D.partition.cell = fun i => (cells i).toReal)
    (w v : Columns → ℚ) (h : D.ClosedPair (fun c => (w c : ℝ)) (fun c => (v c : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lo hi : D.market.Law,
      (∃ p : RationalAtomicLaw (Columns ⊕ J), p.toMeasure = (lo.val : Measure ℝ)) ∧
      (∃ p : RationalAtomicLaw (Columns ⊕ J), p.toMeasure = (hi.val : Measure ℝ)) ∧
      D.PhysicalPair lo hi ∧
      |(D.market.price lo D.target.payoff - D.market.price hi D.target.payoff) -
        (D.closedPrice D.target (fun c => (w c : ℝ)) -
          D.closedPrice D.target (fun c => (v c : ℝ)))| < ε := by
  let P (μ : Measure ℝ) := ∃ law : RationalAtomicLaw (Columns ⊕ J), law.toMeasure = μ
  have hreconstruct (z : Columns → ℚ) (hz : D.Feasible (fun c => (z c : ℝ))) (n : ℕ) :
      P (OneFixingMarket.correctedAnchorMix
        (shiftedLaw D.partition hz.2.1 ((mixStep n) ^ 2)) a.law.val a.reserve (mixStep n)
        (∑ c, excessMoment D.partition (fun j => (z j : ℝ)) c)
        (shiftError D.partition (fun j => (z j : ℝ)) ((mixStep n) ^ 2))) := by
    let t : ℚ := 1 / ((n : ℚ) + 1)
    have ht : (t : ℝ) = mixStep n := by simp [t, mixStep]
    have ht₀ : 0 ≤ t := Rat.cast_nonneg.mp (ht ▸ (mixStep_pos n).le)
    have ht₁ : t ≤ 1 := by exact_mod_cast (show (t : ℝ) ≤ 1 by rw [ht]; exact mixStep_le_one n)
    obtain ⟨law, hlaw⟩ := D.correctedMix_is_rational a aq cells hc z hz t (t ^ 2) ht₀ ht₁
    exact ⟨law, by simpa only [Rat.cast_pow, ht] using hlaw⟩
  exact D.exists_physicalPair_close_with a h P (hreconstruct w h.1) (hreconstruct v h.2.1) hε

end DufetelleMath.MathematicalFinance.OneFixingClosedProgram
