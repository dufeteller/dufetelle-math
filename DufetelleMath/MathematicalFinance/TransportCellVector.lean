import Foundations.MeasureTheory.HalfOpenCellColumns
import DufetelleMath.MathematicalFinance.TransportDualBound
import DufetelleMath.MathematicalFinance.TwoTimeCellCompression

/-! Embed physical cell moments in the relaxed transport coordinates of V13. -/

open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.TwoTimeCellMoments

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

variable {B H I J R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype I] [Fintype J] (D : TwoTimeCellMoments R H I J)

/-- Column weights of the terminal cell at a given initial row. -/
def pathColumn (h : H) (i : I) (j : J) (b : Bool) : R :=
  (D.terminalCell j).columnAmount (D.mass h i j) (D.moment h i j) b

/-- Aggregate terminal weights preserve common terminal cell masses and moments. -/
def terminalColumn (h : H) (j : J) (b : Bool) : R := ∑ i, D.pathColumn h i j b

omit [IsStrictOrderedRing R] [Fintype J] in
theorem terminalColumn_eq_of_common (h k : H) (j : J) (b : Bool)
    (hm : ∑ i, D.mass h i j = ∑ i, D.mass k i j)
    (he : ∑ i, D.moment h i j = ∑ i, D.moment k i j) :
    D.terminalColumn h j b = D.terminalColumn k j b := by
  simp only [terminalColumn, pathColumn, HalfOpenCell.sum_columnAmount, hm, he]

omit [IsStrictOrderedRing R] [Fintype I] in
theorem sum_pathColumn_mass (h : H) (i : I) :
    ∑ jb : J × Bool, (D.terminalCell jb.1).columnMass jb.2 * D.pathColumn h i jb.1 jb.2 =
      D.rowMass h i := by
  rw [Fintype.sum_prod_type, rowMass]
  exact Finset.sum_congr rfl fun j _ =>
    (D.terminalCell j).sum_columnMass_mul_amount (D.mass h i j) (D.moment h i j)

theorem sum_pathColumn_moment (hD : D.Valid) (h : H) (i : I) :
    ∑ jb : J × Bool, (D.terminalCell jb.1).columnMoment jb.2 * D.pathColumn h i jb.1 jb.2 =
      D.rowMoment h i := by
  rw [Fintype.sum_prod_type, rowMoment]
  exact Finset.sum_congr rfl fun j _ =>
    (D.terminalCell j).sum_columnMoment_mul_amount (hD.1 h i j)

theorem sum_pathColumn_le (hD : D.Valid) (hn : ∀ j, 0 ≤ (D.terminalCell j).lower) (h : H) :
    ∑ ijb : I × (J × Bool), D.pathColumn h ijb.1 ijb.2.1 ijb.2.2 ≤ 2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (D.mass h i j + D.moment h i j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun j _ => (D.terminalCell j).sum_columnAmount_le (hn j) (hD.1 h i j)
    _ = 2 := by
      simp only [Finset.sum_add_distrib]
      change (∑ i, D.rowMass h i) + (∑ i, D.rowMoment h i) = 2
      rw [(hD.2.2 h).1, (hD.2.2 h).2, one_add_one_eq_two]

theorem sum_terminalColumn_le (hD : D.Valid) (hn : ∀ j, 0 ≤ (D.terminalCell j).lower) (h : H) :
    ∑ jb : J × Bool, D.terminalColumn h jb.1 jb.2 ≤ 2 := by
  simpa only [terminalColumn, Fintype.sum_prod_type_right] using D.sum_pathColumn_le hD hn h

/-- A payoff in the market LP is a linear form in each model's transport columns.
The value at a right endpoint is evaluated using the left affine piece. -/
def pathValue (p : PayoffPieces R I J) (i : I) (jb : J × Bool) : R :=
  (p.constant i + p.terminalConstant i jb.1) * (D.terminalCell jb.1).columnMass jb.2 +
    (p.initialSlope i + p.terminalSlope i jb.1) * (D.terminalCell jb.1).columnMoment jb.2

/-- The expected payoff retains the terminal ray slope and the one-sided limits. -/
theorem sum_pathValue_mul_paths (hD : D.Valid) (p : PayoffPieces R I J) (h : H) :
    ∑ ijb : I × (J × Bool), D.pathValue p ijb.1 ijb.2 * D.pathColumn h ijb.1 ijb.2.1 ijb.2.2 =
      ∑ i, ((p.constant i * D.rowMass h i + p.initialSlope i * D.rowMoment h i) +
        ∑ j, (p.terminalConstant i j * D.mass h i j + p.terminalSlope i j * D.moment h i j)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  have hb (j : J) :
      ∑ b, D.pathValue p i (j, b) * D.pathColumn h i j b =
        (p.constant i + p.terminalConstant i j) * D.mass h i j +
          (p.initialSlope i + p.terminalSlope i j) * D.moment h i j :=
    (D.terminalCell j).sum_columnAffine_mul_amount (hD.1 h i j) _ _
  simp only [hb, add_mul]
  simp only [rowMass, rowMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

/-- The aggregate block of a model is represented by any model with the same
compressed marginal data. Model path columns stay separate. -/
def transportVector (model : B → H) : TransportColumns B H I (J × Bool) (I × (J × Bool)) → R
  | .inl (b, .inl i) => D.rowMass (model b) i
  | .inl (b, .inr (.inl i)) => D.rowMoment (model b) i
  | .inl (b, .inr (.inr jb)) => D.terminalColumn (model b) jb.1 jb.2
  | .inr (h, (i, jb)) => D.pathColumn h i jb.1 jb.2

theorem transportVector_nonneg (hD : D.Valid) (model : B → H)
    (hn : ∀ i, 0 ≤ (D.initialCell i).lower) :
    ∀ c, 0 ≤ D.transportVector model c := by
  intro c
  rcases c with ⟨b, i | i | jb⟩ | ⟨h, i, jb⟩
  · exact (hD.2.1 (model b) i).1
  · exact (mul_nonneg (hn i) (hD.2.1 (model b) i).1).trans
      ((D.initialCell i).mul_mass_le_moment (hD.2.1 (model b) i))
  · exact Finset.sum_nonneg fun i _ =>
      (D.terminalCell jb.1).columnAmount_nonneg (hD.1 (model b) i jb.1) jb.2
  · exact (D.terminalCell jb.1).columnAmount_nonneg (hD.1 h i jb.1) jb.2

variable [Fintype B] [Fintype H]

theorem transportVector_budget (hD : D.Valid) (model : B → H)
    (hn : ∀ j, 0 ≤ (D.terminalCell j).lower) :
    ∑ c, D.transportVector model c ≤ 4 * (Fintype.card B : R) + 2 * (Fintype.card H : R) :=
  transport_total_mass_le (D.transportVector model)
    (fun b => (hD.2.2 (model b)).1) (fun b => (hD.2.2 (model b)).2)
    (fun b => D.sum_terminalColumn_le hD hn (model b)) (D.sum_pathColumn_le hD hn)

end DufetelleMath.MathematicalFinance.TwoTimeCellMoments
