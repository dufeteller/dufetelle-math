import DufetelleMath.MathematicalFinance.OneFixingClosedExtrema
import DufetelleMath.MathematicalFinance.OneFixingRationalReconstruction
import Foundations.Optimization.RationalPolyhedronOptimum

/-! Rational matrix of the closed one-fixing problem. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization DufetelleMath.Probability

/-- Rational input for both the actual point values and the lateral limits. -/
structure RationalOneFixingPieces (I : Type*) where
  point : I → ℚ
  openLine : I → AffineLine ℚ

namespace RationalOneFixingPieces

variable {I : Type*} (p : RationalOneFixingPieces I)

/-- Use the same values and affine pieces on the real axis. -/
noncomputable def toReal : OneFixingAffinePieces I where
  point i := p.point i
  openLine i := ⟨(p.openLine i).slope, (p.openLine i).intercept⟩

/-- Coefficients of the actual point, lateral endpoint, and tail moment columns. -/
def columnValue (cells : I → HalfOpenCell ℚ) : I ⊕ (I × Bool) → ℚ
  | .inl i => p.point i
  | .inr (i, b) => (p.openLine i).intercept * (cells i).columnMass b +
      (p.openLine i).slope * (cells i).columnMoment b

theorem cast_columnValue (cells : I → HalfOpenCell ℚ) (P : HalfOpenPartition I)
    (hc : P.cell = fun i => (cells i).toReal) (c : I ⊕ (I × Bool)) :
    (p.columnValue cells c : ℝ) = p.toReal.columnValue P c := by
  rcases c with i | ⟨i, b⟩
  · rfl
  · simp [columnValue, OneFixingAffinePieces.columnValue, toReal, hc]

end RationalOneFixingPieces

namespace OneFixingClosedProgram

open OneFixingOuterColumns

variable {I K S : Type*} (D : OneFixingClosedProgram I K S)

local notation "Columns" => I ⊕ (I × Bool)

/-- All market data and payoff pieces are represented by their original fractions. -/
structure RationalData where
  cell : I → HalfOpenCell ℚ
  forward : ℚ
  lower : K → ℚ
  upper : K → ℚ
  put : K → RationalOneFixingPieces I
  target : RationalOneFixingPieces I
  signal : S → RationalOneFixingPieces I
  width : S → ℚ
  cell_eq : D.partition.cell = fun i => (cell i).toReal
  forward_eq : (forward : ℝ) = D.market.forward
  low_eq : ∀ k, (lower k : ℝ) = D.lower k
  up_eq : ∀ k, (upper k : ℝ) = D.upper k
  put_eq : ∀ k, (put k).toReal = (D.put k).pieces
  target_eq : target.toReal = D.target.pieces
  signal_eq : ∀ j, (signal j).toReal = (D.signal j).pieces
  width_eq : ∀ j, (width j : ℝ) = D.width j

/-- Enumerates the inequalities of the two-copy LP. The first Boolean indexes
its two laws. For each equality the two signs are separate rows. -/
inductive ClosureRow (I K S : Type*)
  | nonnegative : Bool → I ⊕ (I × Bool) → ClosureRow I K S
  | totalMass : Bool → Bool → ClosureRow I K S
  | forward : Bool → Bool → ClosureRow I K S
  | put : Bool → K → Bool → ClosureRow I K S
  | signal : S → Bool → ClosureRow I K S
  deriving Fintype

namespace RationalData

variable {D} (q : D.RationalData)

private def sign (b : Bool) : ℚ := if b then 1 else -1

private def inCopy (side : Bool) (coefficient : Columns → ℚ) (x : Bool × Columns) : ℚ :=
  if side = x.1 then coefficient x.2 else 0

private def massColumn (cells : I → HalfOpenCell ℚ) : Columns → ℚ
  | .inl _ => 1
  | .inr (i, b) => (cells i).columnMass b

private def forwardColumn (cells : I → HalfOpenCell ℚ) : Columns → ℚ
  | .inl i => (cells i).lower
  | .inr (i, b) => (cells i).columnMoment b

variable [DecidableEq I]

/-- Coefficient matrix for both laws and all disclosed width constraints. -/
def matrix : ClosureRow I K S → (Bool × Columns) → ℚ
  | .nonnegative side c => inCopy side (fun d => if c = d then -1 else 0)
  | .totalMass side b => inCopy side (fun d => sign b * massColumn q.cell d)
  | .forward side b => inCopy side (fun d => sign b * forwardColumn q.cell d)
  | .put side k b => inCopy side (fun d => sign b * (q.put k).columnValue q.cell d)
  | .signal j b => fun x => -(sign x.1) * sign b * (q.signal j).columnValue q.cell x.2

/-- Right-hand sides, with the old bands and the widths written as inequalities. -/
def rhs : ClosureRow I K S → ℚ
  | .nonnegative _ _ => 0
  | .totalMass _ b => sign b
  | .forward _ b => sign b * q.forward
  | .put _ k b => if b then q.upper k else -q.lower k
  | .signal j _ => q.width j

/-- The objective is the first law's target price minus the second one's. -/
def objective (x : Bool × Columns) : ℚ := -(sign x.1) * q.target.columnValue q.cell x.2

variable [Fintype I]

omit [DecidableEq I] in
private theorem dot_inCopy (side : Bool) (a : Columns → ℚ) (v : Bool × Columns → ℝ) :
    dot (fun x => (inCopy side a x : ℝ)) v = dot (fun c => (a c : ℝ)) (fun c => v (side, c)) := by
  cases side <;> simp [dot, inCopy, Fintype.sum_prod_type]

private theorem dot_single (c : Columns) (z : Columns → ℝ) :
    dot (fun d => (if c = d then (-1 : ℝ) else 0)) z = -z c := by
  simp only [dot, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq I] in
private theorem dot_mass (z : Columns → ℝ) :
    dot (fun c => (massColumn q.cell c : ℝ)) z = ∑ c, probabilityMass D.partition z c := by
  unfold dot
  apply Finset.sum_congr rfl
  rintro (i | ⟨i, b⟩) _
  · simp [massColumn, probabilityMass]
  · simp [massColumn, probabilityMass, q.cell_eq]

omit [DecidableEq I] in
private theorem dot_forward (z : Columns → ℝ) :
    dot (fun c => (forwardColumn q.cell c : ℝ)) z =
      dot ((underlyingPieces D.partition).columnValue D.partition) z := by
  unfold dot
  apply Finset.sum_congr rfl
  rintro (i | ⟨i, b⟩) _
  · simp [forwardColumn, OneFixingAffinePieces.columnValue, underlyingPieces, q.cell_eq, HalfOpenCell.toReal]
  · simp [forwardColumn, OneFixingAffinePieces.columnValue, underlyingPieces, q.cell_eq]

omit [DecidableEq I] in
private theorem dot_payoff (p : RationalOneFixingPieces I) (f : ClosurePayoff D.partition)
    (hp : p.toReal = f.pieces) (z : Columns → ℝ) :
    dot (fun c => (p.columnValue q.cell c : ℝ)) z = D.closedPrice f z := by
  simp only [closedPrice, p.cast_columnValue q.cell D.partition q.cell_eq, hp]

omit [DecidableEq I] in
private theorem dot_signed (b : Bool) (a : Columns → ℚ) (z : Columns → ℝ) :
    dot (fun c => ((sign b * a c : ℚ) : ℝ)) z = (sign b : ℝ) * dot (fun c => (a c : ℝ)) z := by
  simp only [dot, Rat.cast_mul, mul_assoc, Finset.mul_sum]

omit [DecidableEq I] in
private theorem dot_twoCopies (a : Columns → ℚ) (s : ℚ) (v : Bool × Columns → ℝ) :
    dot (fun x => ((-(sign x.1) * s * a x.2 : ℚ) : ℝ)) v = (s : ℝ) *
      (dot (fun c => (a c : ℝ)) (fun c => v (false, c)) -
        dot (fun c => (a c : ℝ)) (fun c => v (true, c))) := by
  simp only [dot, Fintype.sum_prod_type, Fintype.sum_bool, sign, Bool.false_eq_true, ite_false,
    ite_true, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, one_mul,
    mul_assoc, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq I] in
theorem dot_objective (v : Bool × Columns → ℝ) :
    dot (fun x => (q.objective x : ℝ)) v =
      D.closedPrice D.target (fun c => v (false, c)) - D.closedPrice D.target (fun c => v (true, c)) := by
  have h := dot_twoCopies (q.target.columnValue q.cell) 1 v
  simpa only [objective, one_mul, mul_one, Rat.cast_one, q.dot_payoff q.target D.target q.target_eq] using h

private theorem dot_matrix (row : ClosureRow I K S) (v : Bool × Columns → ℝ) :
    dot (fun x => (q.matrix row x : ℝ)) v =
      match row with
      | .nonnegative side c => -v (side, c)
      | .totalMass side b => (sign b : ℝ) * ∑ c, probabilityMass D.partition (fun d => v (side, d)) c
      | .forward side b => (sign b : ℝ) *
          dot ((underlyingPieces D.partition).columnValue D.partition) (fun d => v (side, d))
      | .put side k b => (sign b : ℝ) * D.closedPrice (D.put k) (fun d => v (side, d))
      | .signal j b => (sign b : ℝ) * (D.closedPrice (D.signal j) (fun d => v (false, d)) -
          D.closedPrice (D.signal j) (fun d => v (true, d))) := by
  cases row with
  | nonnegative side c =>
    simp only [matrix, dot_inCopy]
    have he : (fun d : Columns => ((if c = d then -1 else 0 : ℚ) : ℝ)) =
        fun d => if c = d then (-1 : ℝ) else 0 := by
      funext d
      by_cases h : c = d <;> simp [h]
    rw [he, dot_single]
  | totalMass side b => simp only [matrix, dot_inCopy, dot_signed, q.dot_mass]
  | forward side b => simp only [matrix, dot_inCopy, dot_signed, q.dot_forward]
  | put side k b => simp only [matrix, dot_inCopy, dot_signed, q.dot_payoff _ _ (q.put_eq k)]
  | signal j b => simp only [matrix, dot_twoCopies, q.dot_payoff _ _ (q.signal_eq j)]

/-- The rational inequalities are exactly the real closed constraints. -/
theorem mem_polyhedron_iff (v : Bool × Columns → ℝ) :
    v ∈ rationalPolyhedron q.matrix q.rhs ↔
      D.ClosedPair (fun c => v (false, c)) (fun c => v (true, c)) := by
  constructor
  · intro h
    have hrow (row : ClosureRow I K S) : dot (fun x => (q.matrix row x : ℝ)) v ≤ (q.rhs row : ℝ) := h row
    have hnon (side : Bool) (c : Columns) : 0 ≤ v (side, c) := by
      simpa [q.dot_matrix, rhs] using hrow (ClosureRow.nonnegative side c)
    have hp (side : Bool) : D.Feasible (fun c => v (side, c)) := by
      refine ⟨hnon side, ⟨?_, ?_⟩, ?_, ?_⟩
      · rintro (i | ⟨i, b⟩)
        · exact hnon side _
        · have hm : 0 ≤ (D.partition.cell i).columnMass b := by
            unfold HalfOpenCell.columnMass
            split <;> norm_num
          exact mul_nonneg hm (hnon side _)
      · apply le_antisymm
        · simpa [q.dot_matrix, rhs, sign] using hrow (.totalMass side true)
        · simpa [q.dot_matrix, rhs, sign, neg_le_neg_iff] using hrow (.totalMass side false)
      · apply le_antisymm
        · simpa [q.dot_matrix, rhs, sign, q.forward_eq] using hrow (.forward side true)
        · simpa [q.dot_matrix, rhs, sign, q.forward_eq, neg_le_neg_iff] using hrow (.forward side false)
      · intro k
        constructor
        · simpa [q.dot_matrix, rhs, sign, q.low_eq, neg_le_neg_iff] using hrow (.put side k false)
        · simpa [q.dot_matrix, rhs, sign, q.up_eq] using hrow (.put side k true)
    refine ⟨hp false, hp true, fun j => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hneg := hrow (.signal j false)
      rw [q.dot_matrix] at hneg
      simp only [rhs, q.width_eq, sign, Bool.false_eq_true, ite_false, Rat.cast_neg, Rat.cast_one,
        neg_mul, one_mul] at hneg
      linarith
    · simpa [q.dot_matrix, rhs, sign, q.width_eq] using hrow (.signal j true)
  · intro h row
    have hs (side : Bool) : D.Feasible (fun c => v (side, c)) := by
      cases side
      · exact h.1
      · exact h.2.1
    change dot (fun x => (q.matrix row x : ℝ)) v ≤ (q.rhs row : ℝ)
    rw [q.dot_matrix]
    cases row with
    | nonnegative side c => simpa [rhs] using (hs side).1 c
    | totalMass side b =>
      dsimp only
      rw [(hs side).2.1.2]
      simp only [rhs, mul_one, le_refl]
    | forward side b =>
      dsimp only
      rw [(hs side).2.2.1]
      simp only [rhs, Rat.cast_mul, q.forward_eq, le_refl]
    | put side k b =>
      cases b
      · simpa [rhs, sign, q.low_eq, neg_le_neg_iff] using (hs side).2.2.2 k |>.1
      · simpa [rhs, sign, q.up_eq] using (hs side).2.2.2 k |>.2
    | signal j b =>
      obtain ⟨hlo, hhi⟩ := abs_le.mp (h.2.2 j)
      cases b
      · simp [rhs, sign, q.width_eq]
        linarith
      · simpa [rhs, sign, q.width_eq] using hhi

variable [Fintype K] [Fintype S]

/-- The rational part of V13, Lemma 53.2. The closed program has an exact
rational maximizer, whose objective is approached by truly admissible
pairs of finite rational laws at every positive tolerance. -/
theorem exists_rational_max_with_physical_approximation {J : Type*} [Fintype J]
    (a : D.Anchor) (aq : D.RationalAnchor a J) :
    ∃ z : Bool × Columns → ℚ,
      (fun x => (z x : ℝ)) ∈ rationalPolyhedron q.matrix q.rhs ∧
      IsMaxOn (dot (fun x => (q.objective x : ℝ))) (rationalPolyhedron q.matrix q.rhs)
        (fun x => (z x : ℝ)) ∧
      IsLUB {p : ℝ | ∃ lo hi : D.market.Law, D.PhysicalPair lo hi ∧
        D.market.price lo D.target.payoff - D.market.price hi D.target.payoff = p}
        (dot (fun x => (q.objective x : ℝ)) (fun x => (z x : ℝ))) ∧
      ∀ ε > (0 : ℝ), ∃ lo hi : D.market.Law,
        (∃ p : RationalAtomicLaw (Columns ⊕ J), p.toMeasure = (lo.val : Measure ℝ)) ∧
        (∃ p : RationalAtomicLaw (Columns ⊕ J), p.toMeasure = (hi.val : Measure ℝ)) ∧
        D.PhysicalPair lo hi ∧
        |(D.market.price lo D.target.payoff - D.market.price hi D.target.payoff) -
          dot (fun x => (q.objective x : ℝ)) (fun x => (z x : ℝ))| < ε := by
  obtain ⟨w, v, hpair, hmax, hlub⟩ := D.exists_closed_max_isLUB_physical a
  let x (p : Bool × Columns) : ℝ := if p.1 then v p.2 else w p.2
  have hx : x ∈ rationalPolyhedron q.matrix q.rhs := q.mem_polyhedron_iff x |>.mpr hpair
  have hm : IsMaxOn (dot (fun i => (q.objective i : ℝ))) (rationalPolyhedron q.matrix q.rhs) x := by
    intro y hy
    change dot (fun i => (q.objective i : ℝ)) y ≤ dot (fun i => (q.objective i : ℝ)) x
    rw [q.dot_objective, q.dot_objective]
    exact hmax _ _ ((q.mem_polyhedron_iff y).mp hy)
  obtain ⟨z, hz, he⟩ := exists_rat_isMaxOn_rationalPolyhedron_of_attains q.matrix q.rhs _ hx hm
  refine ⟨z, hz, fun y hy => (hm hy).trans_eq he.symm, ?_, ?_⟩
  · rwa [he, q.dot_objective]
  · intro ε hε
    rw [q.dot_objective]
    exact D.exists_rational_physicalPair_close a aq q.cell q.cell_eq (fun c => z (false, c))
      (fun c => z (true, c)) ((q.mem_polyhedron_iff _).mp hz) hε

end RationalData

end OneFixingClosedProgram

end DufetelleMath.MathematicalFinance
