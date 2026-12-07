import Foundations.MeasureTheory.HalfOpenCellMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Barycentres and measurable partitions in half-open intervals

The strict upper inequality is preserved by averaging a positive mass.
No separation from the upper endpoint is required.
-/

namespace DufetelleMath.MeasureTheory

open _root_.MeasureTheory

namespace HalfOpenCell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The mass and integral of a measurable cell obey the strict moment conditions. -/
theorem validMoments_of_integral {cell : HalfOpenCell ℝ} {f : Ω → ℝ} {s : Set Ω}
    (hf : IntegrableOn f s μ)
    (hcell : ∀ᵐ ω ∂μ.restrict s, f ω ∈ cell) :
    cell.ValidMoments (μ.real s) (∫ ω in s, f ω ∂μ) := by
  refine ⟨measureReal_nonneg, ?_, ?_⟩
  · intro hm
    simp [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff).1 hm)]
  · intro hm
    constructor
    · apply (le_div_iff₀ hm).2
      have hlo : (fun _ : Ω => cell.lower) ≤ᵐ[μ.restrict s] f :=
        hcell.mono fun _ h => h.1
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        integral_mono_ae (integrable_const cell.lower) hf hlo
    · intro u hu
      apply (div_lt_iff₀ hm).2
      have hfi : IntegrableOn (fun ω => u - f ω) s μ := (integrable_const u).sub hf
      have hpos : ∀ᵐ ω ∂μ.restrict s, 0 < u - f ω :=
        hcell.mono fun _ h => sub_pos.mpr (h.2 u hu)
      have hsupp : Function.support (fun ω => u - f ω) =ᵐ[μ.restrict s] Set.univ :=
        hpos.mono fun _ h => propext (iff_true_intro (ne_of_gt h))
      have hmass : (μ.restrict s) Set.univ ≠ 0 := by
        rw [Measure.restrict_apply_univ, ← measureReal_ne_zero_iff]
        exact hm.ne'
      have hgap : 0 < ∫ ω in s, (u - f ω) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hfi,
          measure_congr hsupp]
        exact pos_iff_ne_zero.mpr hmass
      rw [integral_sub (integrable_const u) hf, setIntegral_const, smul_eq_mul,
        mul_comm (μ.real s), sub_pos] at hgap
      exact hgap

end HalfOpenCell

theorem HalfOpenCell.measurableSet (cell : HalfOpenCell ℝ) :
    MeasurableSet {x : ℝ | x ∈ cell} := by
  cases hu : cell.upper with
  | none =>
    convert measurableSet_Ici (a := cell.lower) using 1
    ext x
    change (cell.lower ≤ x ∧ (∀ u ∈ cell.upper, x < u)) ↔ cell.lower ≤ x
    simp [hu]
  | some u =>
    convert measurableSet_Ico (a := cell.lower) (b := u) using 1
    ext x
    change (cell.lower ≤ x ∧ (∀ v ∈ cell.upper, x < v)) ↔ cell.lower ≤ x ∧ x < u
    simp [hu]

/-- A partition of the nonnegative axis with physical half-open cells. -/
structure HalfOpenPartition (I : Type*) where
  cell : I → HalfOpenCell ℝ
  nonnegative : ∀ i, 0 ≤ (cell i).lower
  unique_cell : ∀ x : ℝ, 0 ≤ x → ∃! i, x ∈ cell i

namespace HalfOpenPartition

variable {I : Type*} (P : HalfOpenPartition I)

/-- Select the unique cell of a nonnegative observation. The index at zero
also serves as a default outside the physical domain. -/
noncomputable def index (x : ℝ) : I :=
  if hx : 0 ≤ x then (P.unique_cell x hx).exists.choose
  else (P.unique_cell 0 le_rfl).exists.choose

theorem mem_index {x : ℝ} (hx : 0 ≤ x) : x ∈ P.cell (P.index x) := by
  rw [index, dite_eq_left hx]
  exact (P.unique_cell x hx).exists.choose_spec

theorem index_eq_of_mem {x : ℝ} {i : I} (hx : x ∈ P.cell i) : P.index x = i :=
  (P.unique_cell x ((P.nonnegative i).trans hx.1)).unique (P.mem_index ((P.nonnegative i).trans hx.1)) hx

theorem measurable_index [Countable I] [MeasurableSpace I] : Measurable P.index := by
  classical
  apply measurable_to_countable'
  intro i
  have heq : P.index ⁻¹' {i} = {x : ℝ | x ∈ P.cell i} ∪
      (if P.index 0 = i then Set.Iio 0 else ∅) := by
    ext x
    change (P.index x = i) ↔ x ∈ P.cell i ∨ x ∈ (if P.index 0 = i then Set.Iio 0 else ∅)
    by_cases hx : 0 ≤ x
    · have hnot : x ∉ (if P.index 0 = i then Set.Iio 0 else ∅) := by
        split <;> simp [not_lt.mpr hx]
      simpa only [hnot, or_false] using
        ⟨fun h => h ▸ P.mem_index hx, P.index_eq_of_mem⟩
    · have hn : x ∉ P.cell i := fun hi => hx ((P.nonnegative i).trans hi.1)
      have hd : P.index x = P.index 0 := by rw [index, dite_eq_right hx, index, dite_eq_left le_rfl]
      by_cases hi : P.index 0 = i <;> simp [hd, hn, hi, lt_of_not_ge hx]
  rw [heq]
  apply (P.cell i).measurableSet.union
  split
  · exact measurableSet_Iio
  · exact MeasurableSet.empty

end HalfOpenPartition

end DufetelleMath.MeasureTheory
