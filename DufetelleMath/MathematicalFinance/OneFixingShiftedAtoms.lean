import DufetelleMath.MathematicalFinance.OneFixingOuterColumns
import Foundations.Probability.FiniteRealLaw
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Move endpoint-limit columns inside their physical cells. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingOuterColumns

open DufetelleMath.MeasureTheory DufetelleMath.Optimization DufetelleMath.Probability

variable {I : Type*} [Fintype I] (P : HalfOpenPartition I)

local notation "Columns" => I ⊕ (I × Bool)

local instance : MeasurableSpace (I ⊕ (I × Bool)) := ⊤
local instance : MeasurableSingletonClass (I ⊕ (I × Bool)) := ⟨fun _ => trivial⟩

/-- Finite physical mass, including zero on a recession column. -/
noncomputable def probabilityMass (w : Columns → ℝ) : Columns → ℝ
  | .inl i => w (.inl i)
  | .inr (i, b) => (P.cell i).columnMass b * w (.inr (i, b))

/-- Place a lateral atom at distance δ inside the open cell.
A recession column has no physical mass. -/
noncomputable def shiftedNode (δ : ℝ) : Columns → ℝ
  | .inl i => (P.cell i).lower
  | .inr (i, false) => (P.cell i).lower + δ
  | .inr (i, true) => (P.cell i).upper.elim 0 (fun u => u - δ)

omit [Fintype I] in
private theorem openPart_shift_lower (i : I) {δ : ℝ} (hd : 0 < δ)
    (hu : ∀ u ∈ (P.cell i).upper, δ < u - (P.cell i).lower) :
    shiftedNode P δ (.inr (i, false)) ∈ HalfOpenPartition.openPart P i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp [shiftedNode]
    linarith
  · intro u hm
    dsimp [shiftedNode]
    linarith [hu u hm]
  · change (P.cell i).lower + δ ≠ (P.cell i).lower
    linarith

omit [Fintype I] in
private theorem openPart_shift_upper (i : I) {δ u : ℝ} (hd : 0 < δ)
    (hu : (P.cell i).upper = some u) (hs : δ < u - (P.cell i).lower) :
    shiftedNode P δ (.inr (i, true)) ∈ HalfOpenPartition.openPart P i := by
  have he : shiftedNode P δ (.inr (i, true)) = u - δ := by simp [shiftedNode, hu]
  rw [he]
  refine ⟨⟨by linarith, ?_⟩, ?_⟩
  · intro k hk
    have hh : u = k := by simpa [hu] using hk
    rw [← hh]
    linarith
  · change u - δ ≠ (P.cell i).lower
    linarith

omit [Fintype I] in
/-- Each perturbation stays in the nonnegative support when it is smaller
than every finite cell width. -/
theorem shiftedNode_nonnegative {δ : ℝ} (hd : 0 < δ)
    (hu : ∀ i u, u ∈ (P.cell i).upper → δ < u - (P.cell i).lower) (c : Columns) :
    0 ≤ shiftedNode P δ c := by
  rcases c with i | ⟨i, b⟩
  · exact P.nonnegative i
  · cases b
    · exact (P.nonnegative i).trans (openPart_shift_lower P i hd (hu i)).1.1
    · cases h : (P.cell i).upper with
      | none => simp [shiftedNode, h]
      | some u =>
        exact (P.nonnegative i).trans
          (openPart_shift_upper P i hd h (hu i u (by simp [h]))).1.1

/-- The probability law of the moved finitely many physical atoms. -/
noncomputable def shiftedLaw {w : Columns → ℝ} (hw : IsFiniteProbabilityMass (probabilityMass P w))
    (δ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨hw.toMeasure.map (shiftedNode P δ),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem integral_shiftedLaw {w : Columns → ℝ} (hw : IsFiniteProbabilityMass (probabilityMass P w))
    (δ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(shiftedLaw P hw δ : Measure ℝ) =
      ∑ c, probabilityMass P w c * f (shiftedNode P δ c) := by
  change (∫ x, f x ∂hw.toMeasure.map (shiftedNode P δ)) = _
  rw [integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable]
  exact hw.integral_eq_sum _

theorem integrable_shiftedLaw {w : Columns → ℝ} (hw : IsFiniteProbabilityMass (probabilityMass P w))
    (δ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (shiftedLaw P hw δ : Measure ℝ) := by
  change Integrable f (hw.toMeasure.map (shiftedNode P δ))
  exact (integrable_map_measure hf.aestronglyMeasurable (measurable_of_finite _).aemeasurable).mpr
    Integrable.of_finite

theorem ae_nonnegative_shiftedLaw {w : Columns → ℝ} (hw : IsFiniteProbabilityMass (probabilityMass P w))
    {δ : ℝ} (hd : 0 < δ) (hu : ∀ i u, u ∈ (P.cell i).upper → δ < u - (P.cell i).lower) :
    ∀ᵐ x ∂(shiftedLaw P hw δ : Measure ℝ), 0 ≤ x := by
  change ∀ᵐ x ∂hw.toMeasure.map (shiftedNode P δ), x ∈ Ici (0 : ℝ)
  have hmeas : AEMeasurable (shiftedNode P δ) hw.toMeasure := (measurable_of_finite _).aemeasurable
  exact (ae_map_iff hmeas (p := fun x => x ∈ Ici (0 : ℝ)) measurableSet_Ici).mpr
    (Filter.Eventually.of_forall (shiftedNode_nonnegative P hd hu))

omit [Fintype I] in
private theorem single_price_error {w : Columns → ℝ} (hwn : ∀ c, 0 ≤ w c)
    {δ C : ℝ} (hd : 0 < δ)
    (hu : ∀ i u, u ∈ (P.cell i).upper → δ < u - (P.cell i).lower)
    (f : ℝ → ℝ) (p : OneFixingAffinePieces I) (hp : p.Compatible P f)
    (hC : 0 ≤ C) (hsl : ∀ i, |(p.openLine i).slope| ≤ C)
    (htail : ∀ i, (P.cell i).upper = none → (p.openLine i).slope = 0) (c : Columns) :
    |probabilityMass P w c * f (shiftedNode P δ c) - p.columnValue P c * w c| ≤
      C * δ * probabilityMass P w c := by
  rcases c with i | ⟨i, b⟩
  · have hs : f (shiftedNode P δ (.inl i)) = p.point i := hp.1 i
    have hh := mul_nonneg (mul_nonneg hC hd.le) (hwn (.inl i))
    simpa [probabilityMass, OneFixingAffinePieces.columnValue, hs, mul_comm] using hh
  · cases b
    · have hopen := openPart_shift_lower P i hd (hu i)
      have hs := hp.2 i _ hopen
      let g := (p.openLine i).slope
      have he :
          probabilityMass P w (.inr (i, false)) * f (shiftedNode P δ (.inr (i, false))) -
            p.columnValue P (.inr (i, false)) * w (.inr (i, false)) =
          g * δ * w (.inr (i, false)) := by
        rw [hs]
        simp [probabilityMass, HalfOpenCell.columnMass, HalfOpenCell.columnMoment,
          OneFixingAffinePieces.columnValue, AffineLine.eval, shiftedNode, g]
        ring
      rw [he, abs_mul, abs_mul, abs_of_nonneg hd.le, abs_of_nonneg (hwn _)]
      simp only [probabilityMass, HalfOpenCell.columnMass, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsl i) hd.le) (hwn _)
    · cases hup : (P.cell i).upper with
      | none =>
        simp [probabilityMass, HalfOpenCell.columnMass, HalfOpenCell.columnMoment, hup, htail i hup,
          OneFixingAffinePieces.columnValue]
      | some u =>
        have hopen := openPart_shift_upper P i hd hup (hu i u (by simp [hup]))
        have hs := hp.2 i _ hopen
        let g := (p.openLine i).slope
        have he :
            probabilityMass P w (.inr (i, true)) * f (shiftedNode P δ (.inr (i, true))) -
              p.columnValue P (.inr (i, true)) * w (.inr (i, true)) =
            -g * δ * w (.inr (i, true)) := by
          rw [hs]
          simp [probabilityMass, HalfOpenCell.columnMass, HalfOpenCell.columnMoment,
            OneFixingAffinePieces.columnValue, AffineLine.eval, shiftedNode, hup, g]
          ring
        rw [he, abs_mul, abs_mul, abs_neg, abs_of_nonneg hd.le, abs_of_nonneg (hwn _)]
        have hh : probabilityMass P w (.inr (i, true)) = w (.inr (i, true)) := by
          simp [probabilityMass, HalfOpenCell.columnMass, hup]
        rw [hh]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsl i) hd.le) (hwn _)

/-- The price of a measurable contract with constant tail changes by at most
its maximum absolute slope times the size of the lateral shift. -/
theorem integral_shiftedLaw_error {w : Columns → ℝ}
    (hw : IsFiniteProbabilityMass (probabilityMass P w)) (hwn : ∀ c, 0 ≤ w c)
    {δ C : ℝ} (hd : 0 < δ)
    (hu : ∀ i u, u ∈ (P.cell i).upper → δ < u - (P.cell i).lower)
    (f : ℝ → ℝ) (hf : Measurable f) (p : OneFixingAffinePieces I) (hp : p.Compatible P f)
    (hC : 0 ≤ C) (hsl : ∀ i, |(p.openLine i).slope| ≤ C)
    (htail : ∀ i, (P.cell i).upper = none → (p.openLine i).slope = 0) :
    |(∫ x, f x ∂(shiftedLaw P hw δ : Measure ℝ)) - dot (p.columnValue P) w| ≤ C * δ := by
  rw [integral_shiftedLaw P hw δ hf, dot, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, |probabilityMass P w c * f (shiftedNode P δ c) - p.columnValue P c * w c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, C * δ * probabilityMass P w c := Finset.sum_le_sum fun c _ =>
      single_price_error P hwn hd hu f p hp hC hsl htail c
    _ = _ := by rw [← Finset.mul_sum, hw.2, mul_one]

/-- The nonphysical moment attached to a recession column. -/
noncomputable def excessMoment (w : Columns → ℝ) : Columns → ℝ
  | .inl _ => 0
  | .inr (_, false) => 0
  | .inr (i, true) => if (P.cell i).upper = none then w (.inr (i, true)) else 0

/-- The original one-fixing underlying written as a payoff of the split columns. -/
def underlyingPieces : OneFixingAffinePieces I where
  point i := (P.cell i).lower
  openLine _ := ⟨1, 0⟩

omit [Fintype I] in
private theorem underlying_column_split (w : Columns → ℝ) (c : Columns) :
    (underlyingPieces P).columnValue P c * w c =
      probabilityMass P w c * shiftedNode P 0 c + excessMoment P w c := by
  rcases c with i | ⟨i, b⟩
  · simp [underlyingPieces, OneFixingAffinePieces.columnValue, probabilityMass, shiftedNode,
      excessMoment, mul_comm]
  · cases b
    · simp [underlyingPieces, OneFixingAffinePieces.columnValue, probabilityMass, shiftedNode,
        excessMoment, HalfOpenCell.columnMass, HalfOpenCell.columnMoment, mul_comm]
    · cases h : (P.cell i).upper with
      | none =>
        simp [underlyingPieces, OneFixingAffinePieces.columnValue, probabilityMass, shiftedNode,
          excessMoment, HalfOpenCell.columnMass, HalfOpenCell.columnMoment, h]
      | some u =>
        simp [underlyingPieces, OneFixingAffinePieces.columnValue, probabilityMass, shiftedNode,
          excessMoment, HalfOpenCell.columnMass, HalfOpenCell.columnMoment, h, mul_comm]

/-- The perturbation changes the original finite-position first moment by this amount. -/
noncomputable def shiftError (w : Columns → ℝ) (δ : ℝ) : ℝ :=
  ∑ c, probabilityMass P w c * (shiftedNode P δ c - shiftedNode P 0 c)

/-- The physical seed omits the excess moment before reserve correction. -/
theorem shiftedLaw_mean {w : Columns → ℝ} (hw : IsFiniteProbabilityMass (probabilityMass P w))
    (δ : ℝ) :
    ∫ x, x ∂(shiftedLaw P hw δ : Measure ℝ) =
      dot ((underlyingPieces P).columnValue P) w - (∑ c, excessMoment P w c) + shiftError P w δ := by
  have he := integral_shiftedLaw P hw δ (f := id) measurable_id
  simp only [id_eq] at he
  rw [dot, he]
  simp only [underlying_column_split, Finset.sum_add_distrib, add_sub_cancel_right,
    shiftError, mul_sub, Finset.sum_sub_distrib]
  ring

theorem abs_shiftError_le {w : Columns → ℝ} (hw : IsFiniteProbabilityMass (probabilityMass P w))
    {δ : ℝ} (hd : 0 ≤ δ) : |shiftError P w δ| ≤ δ := by
  have hh (c : Columns) : |shiftedNode P δ c - shiftedNode P 0 c| ≤ δ := by
    rcases c with i | ⟨i, b⟩
    · simpa [shiftedNode] using hd
    · cases b
      · simp [shiftedNode, abs_of_nonneg hd]
      · cases hb : (P.cell i).upper with
        | none => simpa [shiftedNode, hb] using hd
        | some u =>
          simp [shiftedNode, hb, abs_of_nonneg hd]
  unfold shiftError
  calc
    _ ≤ ∑ c, |probabilityMass P w c * (shiftedNode P δ c - shiftedNode P 0 c)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, probabilityMass P w c * δ := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul, abs_of_nonneg (hw.1 c)]
      exact mul_le_mul_of_nonneg_left (hh c) (hw.1 c)
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

end OneFixingOuterColumns

end DufetelleMath.MathematicalFinance
