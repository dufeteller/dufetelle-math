import Foundations.MeasureTheory.HalfOpenCellMoments
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Terminal boundary columns for the relaxed transport program of V13, §56.4. -/

open scoped BigOperators

namespace DufetelleMath.MeasureTheory.HalfOpenCell

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (cell : HalfOpenCell R)

/-- An endpoint column has unit mass. The recession column has mass zero. -/
def columnMass (upper : Bool) : R :=
  if upper && cell.upper.isNone then 0 else 1

/-- The moment of an endpoint column is its location. The recession column
in a terminal tail carries unit moment. -/
def columnMoment (upper : Bool) : R :=
  if upper then cell.upper.getD 1 else cell.lower

/-- Coefficients which represent the physical cell masses and moments at the two
outer endpoint columns, or at the lower endpoint and a recession column. -/
def columnAmount (mass moment : R) (upper : Bool) : R :=
  match cell.upper with
  | some u => TwoCellAtoms.mass cell.lower u mass moment upper
  | none => if upper then moment - cell.lower * mass else mass

theorem mul_mass_le_moment {mass moment : R} (h : cell.ValidMoments mass moment) :
    cell.lower * mass ≤ moment := by
  rw [← node_mul_mass h]
  exact mul_le_mul_of_nonneg_right (node_mem h).1 h.1

theorem moment_le_mul_mass {mass moment u : R} (h : cell.ValidMoments mass moment)
    (hu : cell.upper = some u) : moment ≤ u * mass := by
  rw [← node_mul_mass h]
  exact mul_le_mul_of_nonneg_right ((node_mem h).2 u (by simp [hu])).le h.1

theorem columnAmount_nonneg {mass moment : R} (h : cell.ValidMoments mass moment) (b : Bool) :
    0 ≤ cell.columnAmount mass moment b := by
  cases hu : cell.upper with
  | none =>
    cases b
    · simpa [columnAmount, hu] using h.1
    · simpa [columnAmount, hu, sub_nonneg] using cell.mul_mass_le_moment h
  | some u =>
    simpa [columnAmount, hu] using TwoCellAtoms.mass_nonneg
      (cell.lower_lt_upper u (by simp [hu])).le h.1
      (cell.mul_mass_le_moment h) (cell.moment_le_mul_mass h hu) b

omit [IsStrictOrderedRing R] in
theorem sum_columnMass_mul_amount (mass moment : R) :
    ∑ b, cell.columnMass b * cell.columnAmount mass moment b = mass := by
  cases hu : cell.upper with
  | none => simp [columnMass, columnAmount, hu]
  | some u => simpa [columnMass, columnAmount, hu]
      using TwoCellAtoms.sum_mass cell.lower u mass moment

theorem sum_columnMoment_mul_amount {mass moment : R} (h : cell.ValidMoments mass moment) :
    ∑ b, cell.columnMoment b * cell.columnAmount mass moment b = moment := by
  cases hu : cell.upper with
  | none =>
    simp [columnMoment, columnAmount, hu]
  | some u =>
    simpa [columnMoment, columnAmount, TwoCellAtoms.node, hu, mul_comm, Fintype.sum_bool]
      using TwoCellAtoms.sum_moment (cell.mul_mass_le_moment h) (cell.moment_le_mul_mass h hu)

theorem sum_columnAmount_le {mass moment : R} (hl : 0 ≤ cell.lower)
    (h : cell.ValidMoments mass moment) : ∑ b, cell.columnAmount mass moment b ≤ mass + moment := by
  cases hu : cell.upper with
  | none =>
    simp only [Fintype.sum_bool, columnAmount, hu, Bool.false_eq_true, ↓reduceIte]
    simpa [add_comm] using add_le_add (sub_le_self moment (mul_nonneg hl h.1)) (le_refl mass)
  | some u =>
    simp only [columnAmount, hu, TwoCellAtoms.sum_mass, le_add_iff_nonneg_right]
    exact (mul_nonneg hl h.1).trans (cell.mul_mass_le_moment h)

omit [IsStrictOrderedRing R] in
/-- Both coefficients commute with aggregation over any finite set of cells. -/
theorem sum_columnAmount {I : Type*} (mass moment : I → R) (s : Finset I) (b : Bool) :
    ∑ i ∈ s, cell.columnAmount (mass i) (moment i) b =
      cell.columnAmount (∑ i ∈ s, mass i) (∑ i ∈ s, moment i) b := by
  cases hu : cell.upper with
  | none => cases b <;> simp [columnAmount, hu, Finset.sum_sub_distrib, Finset.mul_sum]
  | some u => simpa [columnAmount, hu] using TwoCellAtoms.sum_column cell.lower u mass moment s b

/-- The outer columns preserve affine values on the entire cell, including the terminal tail. -/
theorem sum_columnAffine_mul_amount {mass moment : R} (h : cell.ValidMoments mass moment)
    (constant slope : R) :
    ∑ b, (constant * cell.columnMass b + slope * cell.columnMoment b) *
      cell.columnAmount mass moment b = constant * mass + slope * moment := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    cell.sum_columnMass_mul_amount, cell.sum_columnMoment_mul_amount h]

/-- Interpret the endpoints of a rational cell over the reals. -/
noncomputable def toReal (cell : HalfOpenCell ℚ) : HalfOpenCell ℝ where
  lower := cell.lower
  upper := cell.upper.map Rat.cast
  lower_lt_upper u hu := by
    obtain ⟨r, hr, rfl⟩ := Option.mem_map.mp hu
    exact_mod_cast cell.lower_lt_upper r hr

@[simp] theorem cast_columnMass (cell : HalfOpenCell ℚ) (b : Bool) :
    (cell.columnMass b : ℝ) = (cell.toReal).columnMass b := by
  cases b <;> cases h : cell.upper <;> simp [toReal, HalfOpenCell.columnMass, h]

@[simp] theorem cast_columnMoment (cell : HalfOpenCell ℚ) (b : Bool) :
    (cell.columnMoment b : ℝ) = (cell.toReal).columnMoment b := by
  cases b <;> cases h : cell.upper <;> simp [toReal, HalfOpenCell.columnMoment, h]


end DufetelleMath.MeasureTheory.HalfOpenCell
