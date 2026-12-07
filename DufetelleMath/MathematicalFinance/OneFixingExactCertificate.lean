import DufetelleMath.MathematicalFinance.OneFixingRationalProgram
import Foundations.Optimization.RationalInequalityCertificate

/-! Exact certificates for the before-response price diameter. -/

open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingClosedProgram.RationalData

open DufetelleMath.Optimization DufetelleMath.Probability OneFixingOuterColumns
open Set

variable {I K S : Type*} [Fintype I] [Fintype K] [Fintype S] [DecidableEq I]
  {D : OneFixingClosedProgram I K S} (q : D.RationalData)

local notation "Columns" => I ⊕ (I × Bool)

/-- Test the primal masses, the nonnegative row multipliers, and the agreement
of their objectives by rational arithmetic. -/
def verifyExact (x : Bool × Columns → ℚ) (y : ClosureRow I K S → ℚ) : Bool :=
  RationalInequalityCertificate.verifyOptimum q.matrix q.rhs q.objective x y

/-- The same check supplies an upper bound for genuine models and, with the
strict anchor, identifies their supremum exactly. -/
theorem verifyExact_isLUB (a : D.Anchor) {x : Bool × Columns → ℚ} {y : ClosureRow I K S → ℚ}
    (h : q.verifyExact x y = true) :
    IsLUB {p : ℝ | ∃ lo hi : D.market.Law, D.PhysicalPair lo hi ∧
      D.market.price lo D.target.payoff - D.market.price hi D.target.payoff = p}
      (dot (fun j => (q.objective j : ℝ)) (fun j => (x j : ℝ))) := by
  obtain ⟨hx, hmax⟩ := RationalInequalityCertificate.verifyOptimum_sound_real
    q.matrix q.rhs q.objective h
  obtain ⟨w, v, hpair, hmv, hlub⟩ := D.exists_closed_max_isLUB_physical a
  let z (p : Bool × Columns) : ℝ := if p.1 then v p.2 else w p.2
  have hz : z ∈ rationalPolyhedron q.matrix q.rhs := q.mem_polyhedron_iff z |>.mpr hpair
  have hzmax := hmax hz
  change dot (fun j => (q.objective j : ℝ)) z ≤
    dot (fun j => (q.objective j : ℝ)) (fun j => (x j : ℝ)) at hzmax
  rw [q.dot_objective] at hzmax
  have hobj : dot (fun j => (q.objective j : ℝ)) (fun j => (x j : ℝ)) =
      D.closedPrice D.target w - D.closedPrice D.target v := by
    apply le_antisymm _ hzmax
    rw [q.dot_objective]
    exact hmv _ _ ((q.mem_polyhedron_iff _).mp hx)
  exact hobj ▸ hlub

/-- Every input satisfying the anchor hypotheses with rational market data
admits an accepted primal-dual pair. The anchor here can be a real law. -/
theorem exists_verified_exact (a : D.Anchor) :
    ∃ (x : Bool × Columns → ℚ) (y : ClosureRow I K S → ℚ), q.verifyExact x y = true := by
  obtain ⟨w, v, hpair, hmax, _⟩ := D.exists_closed_max_isLUB_physical a
  let x (p : Bool × Columns) : ℝ := if p.1 then v p.2 else w p.2
  have hx : x ∈ rationalPolyhedron q.matrix q.rhs := q.mem_polyhedron_iff x |>.mpr hpair
  have hm : IsMaxOn (dot (fun i => (q.objective i : ℝ))) (rationalPolyhedron q.matrix q.rhs) x := by
    intro z hz
    change dot (fun i => (q.objective i : ℝ)) z ≤ dot (fun i => (q.objective i : ℝ)) x
    rw [q.dot_objective, q.dot_objective]
    exact hmax _ _ ((q.mem_polyhedron_iff z).mp hz)
  obtain ⟨z, hz, he⟩ := exists_rat_isMaxOn_rationalPolyhedron_of_attains q.matrix q.rhs _ hx hm
  obtain ⟨y, hy⟩ := RationalInequalityCertificate.exists_verified_dual q.matrix q.rhs q.objective hz
    (fun z hz => (hm hz).trans_eq he.symm)
  exact ⟨z, y, hy⟩

end DufetelleMath.MathematicalFinance.OneFixingClosedProgram.RationalData
