import DufetelleMath.MathematicalFinance.OneFixingShiftedAtoms
import Foundations.Probability.RationalAtomicLaw

/-! Rational data in the lateral displacement and reserve reconstruction. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingOuterColumns

open DufetelleMath.MeasureTheory DufetelleMath.Probability

variable {I : Type*} [Fintype I] (P : HalfOpenPartition I)
  (cells : I → HalfOpenCell ℚ)

local notation "Columns" => I ⊕ (I × Bool)

private def rationalMass (w : Columns → ℚ) : Columns → ℚ
  | .inl i => w (.inl i)
  | .inr (i, b) => (cells i).columnMass b * w (.inr (i, b))

private def rationalShiftedNode (δ : ℚ) : Columns → ℚ
  | .inl i => (cells i).lower
  | .inr (i, false) => (cells i).lower + δ
  | .inr (i, true) => (cells i).upper.elim 0 (fun u => u - δ)

private def rationalExcessMoment (w : Columns → ℚ) : Columns → ℚ
  | .inr (i, true) => if (cells i).upper.isNone then w (.inr (i, true)) else 0
  | _ => 0

variable (hc : P.cell = fun i => (cells i).toReal)

include hc in
omit [Fintype I] in
private theorem cast_rationalMass (w : Columns → ℚ) (c : Columns) :
    (rationalMass cells w c : ℝ) = probabilityMass P (fun k => (w k : ℝ)) c := by
  rcases c with i | ⟨i, b⟩
  · rfl
  · simp [rationalMass, probabilityMass, hc]

include hc in
omit [Fintype I] in
private theorem cast_rationalShiftedNode (δ : ℚ) (c : Columns) :
    (rationalShiftedNode cells δ c : ℝ) = shiftedNode P (δ : ℝ) c := by
  rcases c with i | ⟨i, b⟩
  · simp [rationalShiftedNode, shiftedNode, hc, HalfOpenCell.toReal]
  · cases b
    · simp [rationalShiftedNode, shiftedNode, hc, HalfOpenCell.toReal]
    · cases h : (cells i).upper <;>
      simp [rationalShiftedNode, shiftedNode, hc, HalfOpenCell.toReal, h]

include hc in
omit [Fintype I] in
private theorem cast_rationalExcessMoment (w : Columns → ℚ) (c : Columns) :
    (rationalExcessMoment cells w c : ℝ) = excessMoment P (fun k => (w k : ℝ)) c := by
  rcases c with i | ⟨i, b⟩
  · simp [rationalExcessMoment, excessMoment]
  · cases b
    · simp [rationalExcessMoment, excessMoment]
    · cases h : (cells i).upper <;>
      simp [rationalExcessMoment, excessMoment, hc, HalfOpenCell.toReal, h]

include hc in
/-- The nonphysical moment sum is rational when the closed masses are rational. -/
theorem exists_rational_excessMoment (w : Columns → ℚ) :
    ∃ r : ℚ, (r : ℝ) = ∑ c, excessMoment P (fun k => (w k : ℝ)) c := by
  refine ⟨∑ c, rationalExcessMoment cells w c, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun c _ => cast_rationalExcessMoment P cells hc w c

include hc in
/-- Rational displacements have rational first-moment error. -/
theorem exists_rational_shiftError (w : Columns → ℚ) (δ : ℚ) :
    ∃ r : ℚ, (r : ℝ) = shiftError P (fun k => (w k : ℝ)) (δ : ℝ) := by
  refine ⟨∑ c, rationalMass cells w c * (rationalShiftedNode cells δ c - rationalShiftedNode cells 0 c), ?_⟩
  unfold shiftError
  push_cast
  simp only [cast_rationalMass P cells hc, cast_rationalShiftedNode P cells hc, Rat.cast_zero]

include hc in
/-- The shifted physical seed retains rational coordinates and rational probabilities. -/
theorem exists_rational_shiftedLaw (w : Columns → ℚ)
    (hw : IsFiniteProbabilityMass (probabilityMass P (fun k => (w k : ℝ)))) (δ : ℚ) :
    ∃ a : RationalAtomicLaw Columns,
      a.toMeasure = (shiftedLaw P hw (δ : ℝ) : Measure ℝ) := by
  have hn : IsRationalLaw (rationalMass cells w) := by
    refine ⟨fun c => ?_, ?_⟩
    · exact Rat.cast_nonneg.mp ((cast_rationalMass P cells hc w c).symm ▸ hw.1 c)
    · have hsum : ∑ c, (rationalMass cells w c : ℝ) = 1 := by
        simpa only [cast_rationalMass P cells hc] using hw.2
      exact_mod_cast hsum
  refine ⟨⟨rationalShiftedNode cells δ, rationalMass cells w, hn⟩, ?_⟩
  let a : RationalAtomicLaw Columns := ⟨rationalShiftedNode cells δ, rationalMass cells w, hn⟩
  change a.toMeasure = _
  let _ : MeasurableSpace Columns := ⊤
  let _ : MeasurableSingletonClass Columns := ⟨fun _ => trivial⟩
  ext s hs
  rw [a.toMeasure_apply s hs]
  change _ = (hw.toMeasure.map (shiftedNode P (δ : ℝ))) s
  rw [Measure.map_apply (measurable_of_finite _) hs, IsFiniteProbabilityMass.toMeasure,
    PMF.toMeasure_apply_fintype]
  apply Finset.sum_congr rfl
  intro c _
  simp only [IsFiniteProbabilityMass.toPMF, a, cast_rationalMass P cells hc,
    cast_rationalShiftedNode P cells hc]
  by_cases hh : shiftedNode P (δ : ℝ) c ∈ s <;> simp [hh]

end DufetelleMath.MathematicalFinance.OneFixingOuterColumns
