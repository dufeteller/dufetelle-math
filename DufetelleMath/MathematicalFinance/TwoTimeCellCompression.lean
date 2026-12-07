import Foundations.MeasureTheory.HalfOpenCellMoments
import Foundations.Probability.RationalTwoTimeLaw
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simultaneous compression of two-time cell data

This is the reconstruction direction of V13, Theorem 56.1, at the level
of finite masses and first moments. A finite index of models permits one
or two models, using the same two terminal nodes per cell in every model.
-/

open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- Rectangular masses and first terminal moments on two half-open partitions. -/
structure TwoTimeCellMoments (R H I J : Type*) [LT R] where
  initialCell : I → HalfOpenCell R
  terminalCell : J → HalfOpenCell R
  mass : H → I → J → R
  moment : H → I → J → R

namespace TwoTimeCellMoments

variable {R H I J : Type*} [Field R] [LinearOrder R]
  [Fintype I] [Fintype J] (D : TwoTimeCellMoments R H I J)

/-- Mass and moment associated with an initial cell. -/
def rowMass (h : H) (i : I) : R := ∑ j, D.mass h i j

def rowMoment (h : H) (i : I) : R := ∑ j, D.moment h i j

/-- Strict physical constraints before any face closure. -/
def Valid : Prop :=
  (∀ h i j, (D.terminalCell j).ValidMoments (D.mass h i j) (D.moment h i j)) ∧
  (∀ h i, (D.initialCell i).ValidMoments (D.rowMass h i) (D.rowMoment h i)) ∧
  (∀ h, (∑ i, D.rowMass h i) = 1 ∧ (∑ i, D.rowMoment h i) = 1)

def initialNode (h : H) (i : I) : R :=
  (D.initialCell i).node (D.rowMass h i) (D.rowMoment h i)

variable [Fintype H]

/-- Terminal nodes are computed simultaneously for all models and all rows. -/
def terminalUpper (j : J) : R :=
  (D.terminalCell j).sharedUpper
    (fun p : H × I => D.mass p.1 p.2 j)
    (fun p : H × I => D.moment p.1 p.2 j)

def terminalNode (j : J) (b : Bool) : R :=
  TwoCellAtoms.node (D.terminalCell j).lower (D.terminalUpper j) b

def atomMass (h : H) (i : I) (j : J) (b : Bool) : R :=
  TwoCellAtoms.mass (D.terminalCell j).lower (D.terminalUpper j) (D.mass h i j) (D.moment h i j) b

omit [Fintype H] in
theorem initialNode_mem (hD : D.Valid) (h : H) (i : I) :
    D.initialNode h i ∈ D.initialCell i :=
  HalfOpenCell.node_mem (hD.2.1 h i)

theorem terminalNode_mem (hD : D.Valid) (j : J) (b : Bool) :
    D.terminalNode j b ∈ D.terminalCell j := by
  cases b
  · exact (D.terminalCell j).lower_mem
  · exact HalfOpenCell.sharedUpper_mem (fun p : H × I => hD.1 p.1 p.2 j)

omit [Fintype J] in
theorem sum_atoms (h : H) (i : I) (j : J) :
    ∑ b, D.atomMass h i j b = D.mass h i j :=
  TwoCellAtoms.sum_mass _ _ _ _

variable [IsStrictOrderedRing R]

private theorem moment_bounds (hD : D.Valid) (h : H) (i : I) (j : J) :
    (D.terminalCell j).lower * D.mass h i j ≤ D.moment h i j ∧
      D.moment h i j ≤ D.terminalUpper j * D.mass h i j :=
  HalfOpenCell.moment_bounds (hD.1 h i j)
    ((D.terminalCell j).node_le_sharedUpper
      (fun p : H × I => D.mass p.1 p.2 j) (fun p : H × I => D.moment p.1 p.2 j) (h, i))

theorem atomMass_nonneg (hD : D.Valid) (h : H) (i : I) (j : J) (b : Bool) :
    0 ≤ D.atomMass h i j b :=
  TwoCellAtoms.mass_nonneg ((D.terminalCell j).lower_le_sharedUpper _ _)
    (hD.1 h i j).1 (D.moment_bounds hD h i j).1 (D.moment_bounds hD h i j).2 b

theorem sum_atom_moments (hD : D.Valid) (h : H) (i : I) (j : J) :
    ∑ b, D.atomMass h i j b * D.terminalNode j b = D.moment h i j :=
  TwoCellAtoms.sum_moment (D.moment_bounds hD h i j).1 (D.moment_bounds hD h i j).2

omit [IsStrictOrderedRing R] in
theorem sum_row_atoms (h : H) (i : I) :
    ∑ jb : J × Bool, D.atomMass h i jb.1 jb.2 = D.rowMass h i := by
  rw [Fintype.sum_prod_type]
  simp only [D.sum_atoms, rowMass]

theorem sum_row_atom_moments (hD : D.Valid) (h : H) (i : I) :
    ∑ jb : J × Bool, D.atomMass h i jb.1 jb.2 * D.terminalNode jb.1 jb.2 =
      D.initialNode h i * D.rowMass h i := by
  rw [Fintype.sum_prod_type, initialNode, HalfOpenCell.node_mul_mass (hD.2.1 h i)]
  simp only [D.sum_atom_moments hD, rowMoment]

omit [IsStrictOrderedRing R] [Fintype J] in
/-- Equal cell marginals remain equal after splitting a terminal cell. -/
theorem sum_column_atoms_eq {h k : H} (j : J)
    (hn : ∑ i, D.mass h i j = ∑ i, D.mass k i j)
    (hz : ∑ i, D.moment h i j = ∑ i, D.moment k i j) (b : Bool) :
    ∑ i, D.atomMass h i j b = ∑ i, D.atomMass k i j b := by
  simp only [atomMass, TwoCellAtoms.sum_column, hn, hz]

/-- Coefficients of a payoff of the form a(x-cell) + b(x-cell)x + h(x-cell,y). -/
structure PayoffPieces (R I J : Type*) where
  constant : I → R
  initialSlope : I → R
  terminalConstant : I → J → R
  terminalSlope : I → J → R

theorem sum_payoff (hD : D.Valid) (p : PayoffPieces R I J) (h : H) :
    ∑ i, ∑ j, ∑ b, D.atomMass h i j b *
      (p.constant i + p.initialSlope i * D.initialNode h i +
        (p.terminalConstant i j + p.terminalSlope i j * D.terminalNode j b)) =
    ∑ i, ((p.constant i * D.rowMass h i + p.initialSlope i * D.rowMoment h i) +
      ∑ j, (p.terminalConstant i j * D.mass h i j + p.terminalSlope i j * D.moment h i j)) := by
  apply Finset.sum_congr rfl
  intro i _
  have split (j : J) :
      ∑ b, D.atomMass h i j b *
        (p.constant i + p.initialSlope i * D.initialNode h i +
          (p.terminalConstant i j + p.terminalSlope i j * D.terminalNode j b)) =
      (p.constant i + p.initialSlope i * D.initialNode h i) * D.mass h i j +
        (p.terminalConstant i j * D.mass h i j + p.terminalSlope i j * D.moment h i j) := by
    calc
      _ = ∑ b, ((p.constant i + p.initialSlope i * D.initialNode h i) * D.atomMass h i j b +
        (p.terminalConstant i j * D.atomMass h i j b +
          p.terminalSlope i j * (D.atomMass h i j b * D.terminalNode j b))) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, D.sum_atoms,
          D.sum_atom_moments hD]
  simp only [split]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change ((p.constant i + p.initialSlope i * D.initialNode h i) * D.rowMass h i) + _ = _
  rw [add_mul, mul_assoc, initialNode, HalfOpenCell.node_mul_mass (hD.2.1 h i)]

end TwoTimeCellMoments

namespace TwoTimeCellMoments

open DufetelleMath.Probability

variable {H I J : Type*} [Fintype H] [Fintype I] [Fintype J]
  (D : TwoTimeCellMoments ℚ H I J)

/-- The reconstructed rational tree, with at most two nodes per terminal cell. -/
def rationalTree (h : H) : RationalTwoTimeLaw I (J × Bool) where
  initial := D.initialNode h
  terminal jb := D.terminalNode jb.1 jb.2
  mass p := D.atomMass h p.1 p.2.1 p.2.2

theorem rationalTree_isMartingale (hD : D.Valid) (h : H) :
    (D.rationalTree h).IsMartingale := by
  refine ⟨⟨fun p => D.atomMass_nonneg hD h p.1 p.2.1 p.2.2, ?_⟩, ?_⟩
  · rw [rationalTree, Fintype.sum_prod_type]
    simpa only [D.sum_row_atoms] using (hD.2.2 h).1
  · intro i
    simpa only [RationalTwoTimeLaw.initialMass, rationalTree, D.sum_row_atoms, mul_comm]
      using D.sum_row_atom_moments hD h i

theorem rationalTree_commonMarginals {h k : H}
    (hm : ∀ i, D.rowMass h i = D.rowMass k i)
    (he : ∀ i, D.rowMoment h i = D.rowMoment k i)
    (hn : ∀ j, ∑ i, D.mass h i j = ∑ i, D.mass k i j)
    (hz : ∀ j, ∑ i, D.moment h i j = ∑ i, D.moment k i j) :
    (D.rationalTree h).CommonMarginals (D.rationalTree k) := by
  constructor
  · intro i
    simp only [rationalTree, initialNode, hm i, he i, RationalTwoTimeLaw.initialMass, D.sum_row_atoms,
      and_self]
  · intro jb
    exact ⟨rfl, D.sum_column_atoms_eq jb.1 (hn jb.1) (hz jb.1) jb.2⟩

end TwoTimeCellMoments

end DufetelleMath.MathematicalFinance
