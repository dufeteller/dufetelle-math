import Foundations.MeasureTheory.BarycentricWeights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Realization of moments in half-open cells

The terminal nodes in V13, Theorem 56.1 must lie in the physical cells.
The upper node is selected jointly for all the rows and all the models,
including on an unbounded terminal cell.
-/

open scoped BigOperators

namespace DufetelleMath.MeasureTheory

/-- A nonempty half-open interval, allowing an unbounded upper end. -/
structure HalfOpenCell (R : Type*) [LT R] where
  lower : R
  upper : Option R
  lower_lt_upper : ∀ u ∈ upper, lower < u

namespace HalfOpenCell

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

instance : Membership R (HalfOpenCell R) where
  mem cell x := cell.lower ≤ x ∧ ∀ u ∈ cell.upper, x < u

omit [Field R] [IsStrictOrderedRing R] in
theorem lower_mem (cell : HalfOpenCell R) : cell.lower ∈ cell :=
  ⟨le_rfl, cell.lower_lt_upper⟩

/-- An empty cell has zero moment. A live cell has its barycentre inside the interval. -/
def ValidMoments (cell : HalfOpenCell R) (mass moment : R) : Prop :=
  0 ≤ mass ∧ (mass = 0 → moment = 0) ∧ (0 < mass → moment / mass ∈ cell)

/-- The barycentre, with the lower endpoint as a representative for an empty cell. -/
def node (cell : HalfOpenCell R) (mass moment : R) : R :=
  if mass = 0 then cell.lower else moment / mass

omit [IsStrictOrderedRing R] in
theorem node_mem {cell : HalfOpenCell R} {mass moment : R}
    (h : cell.ValidMoments mass moment) : cell.node mass moment ∈ cell := by
  by_cases hm : mass = 0
  · simpa [node, hm] using cell.lower_mem
  · simpa [node, hm] using h.2.2 (lt_of_le_of_ne h.1 (Ne.symm hm))

omit [IsStrictOrderedRing R] in
theorem node_mul_mass {cell : HalfOpenCell R} {mass moment : R}
    (h : cell.ValidMoments mass moment) : cell.node mass moment * mass = moment := by
  by_cases hm : mass = 0
  · simp [node, hm, h.2.1 hm]
  · simp [node, hm]

variable {B : Type*} [Fintype B]

/-- The maximum of the representatives and the lower endpoint.
The endpoint makes the selection well defined even for an empty family. -/
def sharedUpper (cell : HalfOpenCell R) (mass moment : B → R) : R :=
  (insert cell.lower (Finset.univ.image fun b => cell.node (mass b) (moment b))).max'
    ⟨cell.lower, Finset.mem_insert_self _ _⟩

omit [IsStrictOrderedRing R] in
theorem lower_le_sharedUpper (cell : HalfOpenCell R) (mass moment : B → R) :
    cell.lower ≤ cell.sharedUpper mass moment :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

omit [IsStrictOrderedRing R] in
theorem node_le_sharedUpper (cell : HalfOpenCell R) (mass moment : B → R) (b : B) :
    cell.node (mass b) (moment b) ≤ cell.sharedUpper mass moment := by
  unfold sharedUpper
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun c => cell.node (mass c) (moment c)) (Finset.mem_univ b))

omit [IsStrictOrderedRing R] in
theorem sharedUpper_mem {cell : HalfOpenCell R} {mass moment : B → R}
    (h : ∀ b, cell.ValidMoments (mass b) (moment b)) : cell.sharedUpper mass moment ∈ cell := by
  have hm : cell.sharedUpper mass moment ∈
      insert cell.lower (Finset.univ.image fun b => cell.node (mass b) (moment b)) :=
    Finset.max'_mem
      (insert cell.lower (Finset.univ.image fun b => cell.node (mass b) (moment b)))
      ⟨cell.lower, Finset.mem_insert_self _ _⟩
  rcases Finset.mem_insert.mp hm with heq | hmem
  · rw [heq]
    exact cell.lower_mem
  · obtain ⟨b, _, hnode⟩ := Finset.mem_image.mp hmem
    rw [← hnode]
    exact node_mem (h b)

theorem moment_bounds {cell : HalfOpenCell R} {mass moment upper : R}
    (h : cell.ValidMoments mass moment) (hupper : cell.node mass moment ≤ upper) :
    cell.lower * mass ≤ moment ∧ moment ≤ upper * mass := by
  rw [← node_mul_mass h]
  exact ⟨mul_le_mul_of_nonneg_right (node_mem h).1 h.1, mul_le_mul_of_nonneg_right hupper h.1⟩

end HalfOpenCell

namespace TwoCellAtoms

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The two nodes and the two weights, indexed by lower (`false`) and upper (`true`). -/
def node (lower upper : R) (b : Bool) : R := if b then upper else lower

def mass (lower upper n z : R) (b : Bool) : R :=
  if b then upperAtomMass lower upper n z else lowerAtomMass lower upper n z

theorem mass_nonneg {lower upper n z : R} (horder : lower ≤ upper) (hn : 0 ≤ n)
    (hlo : lower * n ≤ z) (hhi : z ≤ upper * n) (b : Bool) :
    0 ≤ mass lower upper n z b := by
  cases b
  · exact lowerAtomMass_nonneg horder hn hhi
  · exact upperAtomMass_nonneg horder hlo

omit [IsStrictOrderedRing R] in
theorem sum_mass (lower upper n z : R) : ∑ b, mass lower upper n z b = n := by
  simpa [Fintype.sum_bool, mass, add_comm] using atomMass_sum lower upper n z

omit [IsStrictOrderedRing R] in
theorem sum_moment {lower upper n z : R} (hlo : lower * n ≤ z) (hhi : z ≤ upper * n) :
    ∑ b, mass lower upper n z b * node lower upper b = z := by
  simpa [Fintype.sum_bool, mass, node, mul_comm, add_comm] using atomMass_moment hlo hhi

variable {I : Type*}

omit [IsStrictOrderedRing R] in
theorem sum_column (lower upper : R) (n z : I → R) (s : Finset I) (b : Bool) :
    ∑ i ∈ s, mass lower upper (n i) (z i) b =
      mass lower upper (∑ i ∈ s, n i) (∑ i ∈ s, z i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => cases b <;> simp [mass, upperAtomMass, lowerAtomMass]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    cases b
    · simp [mass, lowerAtomMass, upperAtomMass_add]
      ring
    · simp [mass, upperAtomMass_add]

end TwoCellAtoms

end DufetelleMath.MeasureTheory
