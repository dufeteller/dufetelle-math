import DufetelleMath.MathematicalFinance.TransportCellVector
import Foundations.Optimization.RationalCertificate

/-! The finite outer transport problem of V13, §56.4, with market and signal rows. -/

open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization TwoTimeCellMoments

/-- Additive piecewise affine payoffs for instruments depending on the two marginals. -/
structure MarginalPieces (R I J : Type*) where
  firstConstant : I → R
  firstSlope : I → R
  lastConstant : J → R
  lastSlope : J → R

/-- Marginal rows contain normalization, cell bounds and quoted instruments.
Model rows link the path variables with their aggregate block. -/
abbrev TransportRows (B H I J Q S : Type*) :=
  (B × (Bool ⊕ ((I × Bool) ⊕ Q))) ⊕ ((H × ((J × Bool) ⊕ (I × Bool))) ⊕ S)

/-- Market data and the signed objective. A model selects its aggregate block.
An extra row can constrain a signed combination of expected signal payoffs. -/
structure TransportProgram (R B H I J Q S : Type*) [LT R] where
  initialCell : I → HalfOpenCell R
  terminalCell : J → HalfOpenCell R
  block : H → B
  quote : Q → MarginalPieces R I J
  quoteBand : B → Q → Interval R
  signal : S → H → PayoffPieces R I J
  signalBand : S → Interval R
  payoff : H → PayoffPieces R I J

/-- Interpret the affine payoff coefficients as real numbers. -/
noncomputable def TwoTimeCellMoments.PayoffPieces.toReal {I J : Type*} (p : PayoffPieces ℚ I J) : PayoffPieces ℝ I J :=
  ⟨fun i => p.constant i, fun i => p.initialSlope i,
    fun i j => p.terminalConstant i j, fun i j => p.terminalSlope i j⟩

/-- Interpret the affine marginal coefficients as real numbers. -/
noncomputable def MarginalPieces.toReal {I J : Type*} (p : MarginalPieces ℚ I J) : MarginalPieces ℝ I J :=
  ⟨fun i => p.firstConstant i, fun i => p.firstSlope i,
    fun j => p.lastConstant j, fun j => p.lastSlope j⟩

namespace TransportProgram

variable {R B H I J Q S : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

local notation "Col" => TransportColumns B H I (J × Bool) (I × (J × Bool))
local notation "Row" => TransportRows B H I J Q S

private def pick {A : Type*} [DecidableEq A] (a b : A) : R := if b = a then 1 else 0

variable [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J]

private def aggregate (b : B) (mass moment : I → R) (terminal : J × Bool → R) :
    Col → R
  | .inl (b', k) => if b' = b then k.elim mass (Sum.elim moment terminal) else 0
  | .inr _ => 0

private def model (h : H) (path : I × (J × Bool) → R) : Col → R
  | .inl _ => 0
  | .inr (h', k) => if h' = h then path k else 0

variable (P : TransportProgram R B H I J Q S)

private def path (p : PayoffPieces R I J) (i : I) (jb : J × Bool) : R :=
  (p.constant i + p.terminalConstant i jb.1) * (P.terminalCell jb.1).columnMass jb.2 +
    (p.initialSlope i + p.terminalSlope i jb.1) * (P.terminalCell jb.1).columnMoment jb.2

private def last (p : MarginalPieces R I J) (jb : J × Bool) : R :=
  p.lastConstant jb.1 * (P.terminalCell jb.1).columnMass jb.2 +
    p.lastSlope jb.1 * (P.terminalCell jb.1).columnMoment jb.2

private def matrix : Row → Col → R
  | .inl (b, .inl false) => aggregate b (fun _ => 1) 0 0
  | .inl (b, .inl true) => aggregate b 0 (fun _ => 1) 0
  | .inl (b, .inr (.inl (i, false))) =>
    aggregate b (fun k => (P.initialCell i).lower * pick i k) (fun k => -pick i k) 0
  | .inl (b, .inr (.inl (i, true))) =>
    match (P.initialCell i).upper with
    | none => 0
    | some u => aggregate b (fun k => -u * pick i k) (pick i) 0
  | .inl (b, .inr (.inr q)) =>
    aggregate b (P.quote q).firstConstant (P.quote q).firstSlope (P.last (P.quote q))
  | .inr (.inl (h, .inl jb)) => fun c =>
    model h (fun k => pick jb k.2) c - aggregate (P.block h) 0 0 (pick jb) c
  | .inr (.inl (h, .inr (i, false))) => fun c =>
    model h (fun k => pick i k.1 * (P.terminalCell k.2.1).columnMass k.2.2) c -
      aggregate (P.block h) (pick i) 0 0 c
  | .inr (.inl (h, .inr (i, true))) => fun c =>
    model h (fun k => pick i k.1 * (P.terminalCell k.2.1).columnMoment k.2.2) c -
      aggregate (P.block h) 0 (pick i) 0 c
  | .inr (.inr s) => fun c => c.elim (fun _ => 0) fun (h, (i, jb)) => P.path (P.signal s h) i jb

private def band : Row → Interval R
  | .inl (_, .inl _) => ⟨some 1, some 1⟩
  | .inl (_, .inr (.inl _)) => ⟨none, some 0⟩
  | .inl (b, .inr (.inr q)) => P.quoteBand b q
  | .inr (.inl _) => ⟨some 0, some 0⟩
  | .inr (.inr s) => P.signalBand s

variable [Fintype B] [Fintype H] [Fintype I] [Fintype J]

/-- Every physical law gives a feasible vector. The right edge of a cell may
encode a one-sided value, and the unbounded terminal cell has a slope column. -/
def linearProblem : LinearProblem Row Col R where
  matrix := P.matrix
  rows := P.band
  objective c := c.elim (fun _ => 0) fun (h, (i, jb)) => P.path (P.payoff h) i jb
  massBudget := 4 * (Fintype.card B : R) + 2 * (Fintype.card H : R)

/-- An affine payoff integral in terms of strict cell masses and moments. -/
def modelPrice (D : TwoTimeCellMoments R H I J) (p : PayoffPieces R I J) (h : H) : R :=
  ∑ i, ((p.constant i * D.rowMass h i + p.initialSlope i * D.rowMoment h i) +
    ∑ j, (p.terminalConstant i j * D.mass h i j + p.terminalSlope i j * D.moment h i j))

/-- The expected prices of the quoted contracts, expressed in common cell moments. -/
def marginalPrice (D : TwoTimeCellMoments R H I J) (p : MarginalPieces R I J) (h : H) : R :=
  (∑ i, p.firstConstant i * D.rowMass h i) +
    (∑ i, p.firstSlope i * D.rowMoment h i) +
    (∑ j, (p.lastConstant j * (∑ i, D.mass h i j) + p.lastSlope j * (∑ i, D.moment h i j)))

variable {P} {D : TwoTimeCellMoments R H I J} (rep : B → H)

omit [IsStrictOrderedRing R] [DecidableEq H] [DecidableEq I] [DecidableEq J] in
private theorem dot_aggregate (b : B) (mass moment : I → R) (terminal : J × Bool → R) :
    dot (aggregate b mass moment terminal) (D.transportVector rep) =
      (∑ i, mass i * D.rowMass (rep b) i) + (∑ i, moment i * D.rowMoment (rep b) i) +
        ∑ jb : J × Bool, terminal jb * D.terminalColumn (rep b) jb.1 jb.2 := by
  classical
  simp only [dot, aggregate, TwoTimeCellMoments.transportVector, Fintype.sum_sum_type, zero_mul,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, ite_mul]
  rw [Finset.sum_eq_single b]
  · simp [add_assoc]
  · intro l _ hl
    simp [hl]
  · simp

omit [IsStrictOrderedRing R] [DecidableEq B] [DecidableEq I] [DecidableEq J] in
private theorem dot_model (h : H) (f : I × (J × Bool) → R) :
    dot (model h f) (D.transportVector rep) =
      ∑ k : I × (J × Bool), f k * D.pathColumn h k.1 k.2.1 k.2.2 := by
  classical
  simp only [dot, model, TwoTimeCellMoments.transportVector, Fintype.sum_sum_type, zero_mul,
    Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, ite_mul]
  rw [Finset.sum_eq_single h]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

omit [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J]
  [Fintype B] [Fintype H] in
private theorem sum_last (hD : D.Valid) (h : H) (p : MarginalPieces R I J)
    (ht : P.terminalCell = D.terminalCell) :
    ∑ jb : J × Bool, P.last p jb * D.terminalColumn h jb.1 jb.2 =
      ∑ j, (p.lastConstant j * (∑ i, D.mass h i j) + p.lastSlope j * (∑ i, D.moment h i j)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [last, ht, TwoTimeCellMoments.terminalColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hc (i : I) :
      ∑ b, (p.lastConstant j * (D.terminalCell j).columnMass b +
        p.lastSlope j * (D.terminalCell j).columnMoment b) * D.pathColumn h i j b =
        p.lastConstant j * D.mass h i j + p.lastSlope j * D.moment h i j :=
    (D.terminalCell j).sum_columnAffine_mul_amount (hD.1 h i j) _ _
  simp only [hc, Finset.sum_add_distrib, ← Finset.mul_sum]

omit [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J] in
private theorem dot_pathValues (hD : D.Valid) (f : H → PayoffPieces R I J)
    (ht : P.terminalCell = D.terminalCell) :
    dot (fun c : Col => c.elim (fun _ => 0) fun (h, (i, jb)) => P.path (f h) i jb)
      (D.transportVector rep) = ∑ h, modelPrice D (f h) h := by
  simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [modelPrice, ← D.sum_pathValue_mul_paths hD (f h) h]
  apply Finset.sum_congr rfl
  rintro ⟨i, jb⟩ _
  simp [path, pathValue, transportVector, ht]

/-- The objective is the signed sum of the actual model prices. -/
theorem objective_transportVector (hD : D.Valid) (ht : P.terminalCell = D.terminalCell) :
    dot P.linearProblem.objective (D.transportVector rep) = ∑ h, modelPrice D (P.payoff h) h :=
  dot_pathValues rep hD P.payoff ht

omit [IsStrictOrderedRing R] [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J] in
private theorem dot_sub (a b : Col → R) :
    dot (fun c => a c - b c) (D.transportVector rep) =
      dot a (D.transportVector rep) - dot b (D.transportVector rep) := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_pick {A : Type*} [Fintype A] [DecidableEq A] (a : A) (f : A → R) :
    ∑ k, pick a k * f k = f a := by
  simp [pick, ite_mul]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_pick_left {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A]
    (a : A) (f : A × C → R) : ∑ k : A × C, pick a k.1 * f k = ∑ c, f (a, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [pick]
  · intro l _ hl
    simp [pick, hl]
  · simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_pick_right {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (c : C) (f : A × C → R) : ∑ k : A × C, pick c k.2 * f k = ∑ a, f (a, c) := by
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single c]
  · simp [pick]
  · intro l _ hl
    simp [pick, hl]
  · simp

/-- All strict physical cell moments satisfying the quote bands and signal bounds
are feasible for the outer problem. Models in the same block share both marginals. -/
theorem feasible_transportVector [Fintype Q] [Fintype S] (hD : D.Valid)
    (hi : P.initialCell = D.initialCell) (ht : P.terminalCell = D.terminalCell)
    (hni : ∀ i, 0 ≤ (D.initialCell i).lower) (hnt : ∀ j, 0 ≤ (D.terminalCell j).lower)
    (hm : ∀ h i, D.rowMass h i = D.rowMass (rep (P.block h)) i)
    (he : ∀ h i, D.rowMoment h i = D.rowMoment (rep (P.block h)) i)
    (hn : ∀ h j, ∑ i, D.mass h i j = ∑ i, D.mass (rep (P.block h)) i j)
    (hz : ∀ h j, ∑ i, D.moment h i j = ∑ i, D.moment (rep (P.block h)) i j)
    (hq : ∀ b q, (P.quoteBand b q).Contains (marginalPrice D (P.quote q) (rep b)))
    (hs : ∀ s, (P.signalBand s).Contains (∑ h, modelPrice D (P.signal s h) h)) :
    P.linearProblem.Feasible (D.transportVector rep) := by
  refine ⟨D.transportVector_nonneg hD rep hni, ?_, D.transportVector_budget hD rep hnt⟩
  intro row
  rcases row with ⟨b, f | ⟨i, f⟩ | q⟩ | ⟨h, jb | ⟨i, f⟩⟩ | s
  · cases f <;>
      simp [linearProblem, matrix, band, multiply, dot_aggregate, Interval.Contains, hD.2.2]
  · have hh := hD.2.1 (rep b) i
    cases f
    · simpa [linearProblem, matrix, band, multiply, dot_aggregate, Interval.Contains, hi,
        pick, mul_ite, ite_mul] using (sub_nonpos.mpr ((D.initialCell i).mul_mass_le_moment hh))
    · cases hu : (D.initialCell i).upper with
      | none => simp [linearProblem, matrix, band, multiply, dot, Interval.Contains, hi, hu]
      | some u =>
        simpa [linearProblem, matrix, band, multiply, dot_aggregate, Interval.Contains, hi, hu,
          pick, mul_ite, ite_mul, ← sub_eq_add_neg, add_comm] using
          (sub_nonpos.mpr ((D.initialCell i).moment_le_mul_mass hh hu))
  · simpa [linearProblem, matrix, band, multiply, dot_aggregate, sum_last hD _ _ ht,
      marginalPrice] using hq b q
  · simp only [linearProblem, matrix, band, multiply, dot_sub, dot_model, dot_aggregate,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_pick, sum_pick_right]
    change (⟨some 0, some 0⟩ : Interval R).Contains
      (D.terminalColumn h jb.1 jb.2 - D.terminalColumn (rep (P.block h)) jb.1 jb.2)
    rw [D.terminalColumn_eq_of_common h (rep (P.block h)) jb.1 jb.2
      (hn h jb.1) (hz h jb.1)]
    simp [Interval.Contains]
  · cases f
    · simp only [linearProblem, matrix, band, multiply, dot_sub, dot_model, dot_aggregate,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_assoc, sum_pick, sum_pick_left, ht]
      rw [D.sum_pathColumn_mass, hm]
      simp [Interval.Contains]
    · simp only [linearProblem, matrix, band, multiply, dot_sub, dot_model, dot_aggregate,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_assoc,
        sum_pick, sum_pick_left, ht]
      rw [D.sum_pathColumn_moment hD, he]
      simp [Interval.Contains]
  · simpa [linearProblem, matrix, band, multiply, dot_pathValues rep hD (P.signal s) ht] using hs s

section Rational

/-- Rational partitions, coefficients and intervals interpreted over the real numbers. -/
noncomputable def toReal (T : TransportProgram ℚ B H I J Q S) : TransportProgram ℝ B H I J Q S where
  initialCell i := (T.initialCell i).toReal
  terminalCell j := (T.terminalCell j).toReal
  block := T.block
  quote q := (T.quote q).toReal
  quoteBand b q := (T.quoteBand b q).toReal
  signal s h := (T.signal s h).toReal
  signalBand s := (T.signalBand s).toReal
  payoff h := (T.payoff h).toReal

private theorem cast_pick {A : Type*} [DecidableEq A] (a b : A) :
    ((pick a b : ℚ) : ℝ) = pick a b := by
  by_cases h : b = a <;> simp [pick, h]

omit [DecidableEq H] [DecidableEq I] [DecidableEq J]
  [Fintype B] [Fintype H] [Fintype I] [Fintype J] in
private theorem cast_aggregate (b : B) (m e : I → ℚ) (t : J × Bool → ℚ) (c : Col) :
    (↑(aggregate (R := ℚ) b m e t c) : ℝ) =
      aggregate b (fun i => (m i : ℝ)) (fun i => (e i : ℝ)) (fun j => (t j : ℝ)) c := by
  rcases c with ⟨k, i | i | j⟩ | _
  · by_cases h : k = b <;> simp [aggregate, h]
  · by_cases h : k = b <;> simp [aggregate, h]
  · by_cases h : k = b <;> simp [aggregate, h]
  · simp [aggregate]

omit [DecidableEq B] [DecidableEq I] [DecidableEq J]
  [Fintype B] [Fintype H] [Fintype I] [Fintype J] in
private theorem cast_model (h : H) (p : I × (J × Bool) → ℚ) (c : Col) :
    (↑(model (R := ℚ) h p c) : ℝ) = model h (fun k => (p k : ℝ)) c := by
  rcases c with _ | ⟨k, jb⟩
  · simp [model]
  · by_cases e : k = h <;> simp [model, e]

omit [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J]
  [Fintype B] [Fintype H] [Fintype I] [Fintype J] in
private theorem cast_path (T : TransportProgram ℚ B H I J Q S)
    (p : PayoffPieces ℚ I J) (i : I) (jb : J × Bool) :
    (T.path p i jb : ℝ) = T.toReal.path (p.toReal) i jb := by
  simp [path, toReal, PayoffPieces.toReal, HalfOpenCell.cast_columnMass, HalfOpenCell.cast_columnMoment]

omit [DecidableEq B] [DecidableEq H] [DecidableEq I] [DecidableEq J]
  [Fintype B] [Fintype H] [Fintype I] [Fintype J] in
private theorem cast_last (T : TransportProgram ℚ B H I J Q S)
    (p : MarginalPieces ℚ I J) (jb : J × Bool) :
    (T.last p jb : ℝ) = T.toReal.last (p.toReal) jb := by
  simp [last, toReal, MarginalPieces.toReal, HalfOpenCell.cast_columnMass, HalfOpenCell.cast_columnMoment]

omit [Fintype I] [Fintype J] in
/-- Building the outer matrix and interpreting its rational coefficients commute. -/
theorem linearProblem_toReal (T : TransportProgram ℚ B H I J Q S) :
    T.linearProblem.toReal = T.toReal.linearProblem := by
  change LinearProblem.mk _ _ _ _ = LinearProblem.mk _ _ _ _
  congr 1
  · funext r c
    change (T.matrix r c : ℝ) = T.toReal.matrix r c
    rcases r with ⟨b, f | ⟨i, f⟩ | q⟩ | ⟨h, jb | ⟨i, f⟩⟩ | s
    · cases f <;> simp [matrix, cast_aggregate,
        show (fun _ : I => (0 : ℝ)) = 0 from rfl,
        show (fun _ : J × Bool => (0 : ℝ)) = 0 from rfl]
    · cases f
      · simp [matrix, cast_aggregate, cast_pick, toReal, HalfOpenCell.toReal,
          show (fun _ : J × Bool => (0 : ℝ)) = 0 from rfl]
      · cases hu : (T.initialCell i).upper <;>
          simp [matrix, toReal, HalfOpenCell.toReal, hu, cast_aggregate, cast_pick,
            show (fun _ : J × Bool => (0 : ℝ)) = 0 from rfl]
    · simp only [matrix, cast_aggregate, cast_last]
      rfl
    · simp [matrix, cast_model, cast_aggregate, cast_pick, toReal,
        show (fun _ : I => (0 : ℝ)) = 0 from rfl]
    · cases f <;> simp [matrix, cast_model, cast_aggregate, cast_pick,
        HalfOpenCell.cast_columnMass, HalfOpenCell.cast_columnMoment, toReal,
        show (fun _ : I => (0 : ℝ)) = 0 from rfl,
        show (fun _ : J × Bool => (0 : ℝ)) = 0 from rfl]
    · rcases c with _ | ⟨h, i, jb⟩
      · simp [matrix]
      · exact cast_path T (T.signal s h) i jb
  · funext r
    change (T.band r).toReal = T.toReal.band r
    rcases r with ⟨b, f | iflag | q⟩ | ⟨h, hf⟩ | s <;>
      simp [band, toReal, Interval.toReal]
  · funext c
    rcases c with _ | ⟨h, i, jb⟩
    · simp [linearProblem]
    · exact cast_path T (T.payoff h) i jb
  · simp [linearProblem]

end Rational

section ColumnResidual

variable [Fintype Q] [Fintype S]
  (T : TransportProgram ℚ B H I J Q S)

/-- Model-path columns touch three balance rows and the signal rows.
Aggregate columns retain the general transpose formula. -/
def columnMultiplier (y : Row → ℚ) (c : Col) : ℚ :=
  match c with
  | .inl a => transposeMultiply T.linearProblem.matrix y (.inl a)
  | .inr (h, (i, jb)) =>
    y (.inr (.inl (h, .inl jb))) +
      (T.terminalCell jb.1).columnMass jb.2 * y (.inr (.inl (h, .inr (i, false)))) +
      (T.terminalCell jb.1).columnMoment jb.2 * y (.inr (.inl (h, .inr (i, true)))) +
      ∑ s, T.path (T.signal s h) i jb * y (.inr (.inr s))

omit [Fintype B] [Fintype H] [Fintype I] [Fintype J] [Fintype Q] [Fintype S] in
private theorem aggregate_matrix_path_zero (r : B × (Bool ⊕ ((I × Bool) ⊕ Q)))
    (h : H) (i : I) (jb : J × Bool) :
    T.matrix (.inl r) (.inr (h, (i, jb))) = 0 := by
  rcases r with ⟨b, f | ⟨k, f⟩ | q⟩
  · cases f <;> simp [matrix, aggregate]
  · cases f
    · simp [matrix, aggregate]
    · cases hu : (T.initialCell k).upper <;> simp [matrix, aggregate, hu]
  · simp [matrix, aggregate]

theorem columnMultiplier_eq (y : Row → ℚ) (c : Col) :
    T.columnMultiplier y c = transposeMultiply T.linearProblem.matrix y c := by
  rcases c with a | ⟨h, i, jb⟩
  · rfl
  · simp only [columnMultiplier, transposeMultiply, linearProblem, Fintype.sum_sum_type,
      aggregate_matrix_path_zero, zero_mul, Finset.sum_const_zero, zero_add]
    apply congrArg₂ (· + ·) _ _
    swap
    · simp [matrix]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
    · simp only [Fintype.sum_sum_type]
      have hterm :
          (∑ k : J × Bool, T.matrix (.inr (.inl (h, .inl k))) (.inr (h, i, jb)) *
            y (.inr (.inl (h, .inl k)))) = y (.inr (.inl (h, .inl jb))) := by
        simp [matrix, model, aggregate, pick, ite_mul]
      have hrows (k : I) (f : Bool) :
          T.matrix (.inr (.inl (h, .inr (k, f)))) (.inr (h, i, jb)) =
            pick k i * (if f then (T.terminalCell jb.1).columnMoment jb.2
              else (T.terminalCell jb.1).columnMass jb.2) := by
        cases f <;> simp [matrix, model, aggregate]
      rw [hterm]
      simp only [Fintype.sum_prod_type, hrows, Fintype.sum_bool, Bool.false_eq_true,
        ↓reduceIte, pick, ite_mul, one_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
      ac_rfl
    · intro k _ hne
      have hh (r : (J × Bool) ⊕ (I × Bool)) :
          T.matrix (.inr (.inl (k, r))) (.inr (h, i, jb)) = 0 := by
        rcases r with m | ⟨i', f⟩
        · simp [matrix, model, aggregate, Ne.symm hne]
        · cases f <;> simp [matrix, model, aggregate, Ne.symm hne]
      simp [hh]
    · simp

/-- Verify a transport upper certificate without recomputing zero path-column entries. -/
def verifyTransportUpper (certificate : UpperCertificate Row ℚ) (bound : ℚ) : Bool :=
  let p := T.linearProblem
  decide ((∀ i, (p.rows i).support (certificate.multiplier i) = some (certificate.rowCap i)) ∧
    0 ≤ certificate.residualBound ∧
    (∀ j, p.objective j - T.columnMultiplier certificate.multiplier j ≤ certificate.residualBound) ∧
    p.dualBound certificate ≤ bound)

theorem verifyTransportUpper_eq (certificate : UpperCertificate Row ℚ) (bound : ℚ) :
    T.verifyTransportUpper certificate bound = T.linearProblem.verifyUpper certificate bound := by
  apply Bool.eq_iff_iff.mpr
  rw [T.linearProblem.verifyUpper_eq_true]
  simp only [verifyTransportUpper, decide_eq_true_eq, T.columnMultiplier_eq, LinearProblem.ValidUpper]

end ColumnResidual

end TransportProgram

end DufetelleMath.MathematicalFinance
