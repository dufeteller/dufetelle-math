/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Linear upper-bound certificates

A nonnegative vector satisfies finite linear interval constraints and a
bound on its total mass. A signed multiplier certifies an objective upper
bound, allowing a uniform upper bound on the dual residual.

The ordered-ring proof applies to rational certificates and to real
feasible vectors. No optimization algorithm is part of the proof.
-/

open scoped BigOperators

namespace DufetelleMath.Optimization

variable {I J R : Type*} [Fintype I] [Fintype J]

/-- The pairing of two vectors indexed by the same finite type. -/
def dot [NonUnitalNonAssocSemiring R] (x y : J → R) : R :=
  ∑ j, x j * y j

/-- A matrix given by its row and column coordinates, applied to a column vector. -/
def multiply [NonUnitalNonAssocSemiring R] (A : I → J → R) (x : J → R) : I → R :=
  fun i => dot (A i) x

/-- The column vector obtained by multiplying the transpose of a matrix. -/
def transposeMultiply [NonUnitalNonAssocSemiring R] (A : I → J → R) (y : I → R) : J → R :=
  fun j => ∑ i, A i j * y i

theorem dot_transposeMultiply [CommSemiring R] (A : I → J → R)
    (x : J → R) (y : I → R) :
    dot (transposeMultiply A y) x = dot y (multiply A x) := by
  simp only [dot, transposeMultiply, multiply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

/-- A closed interval, allowing either endpoint to be infinite. Equal finite endpoints
represent an equality constraint. -/
structure Interval (R : Type*) where
  lower : Option R
  upper : Option R

/-- Membership in the interval of a linear constraint. -/
def Interval.Contains [LE R] (interval : Interval R) (x : R) : Prop :=
  interval.lower.elim True (fun l => l ≤ x) ∧ interval.upper.elim True (fun u => x ≤ u)

instance [LE R] [DecidableLE R] (interval : Interval R) (x : R) :
    Decidable (interval.Contains x) :=
  match interval with
  | ⟨none, none⟩ => inferInstanceAs (Decidable (True ∧ True))
  | ⟨none, some u⟩ => inferInstanceAs (Decidable (True ∧ x ≤ u))
  | ⟨some l, none⟩ => inferInstanceAs (Decidable (l ≤ x ∧ True))
  | ⟨some l, some u⟩ => inferInstanceAs (Decidable (l ≤ x ∧ x ≤ u))

/-- Linear interval constraints and a total mass budget for a nonnegative vector. -/
structure LinearProblem (I J R : Type*) where
  matrix : I → J → R
  rows : I → Interval R
  objective : J → R
  massBudget : R

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The finite support bound of a signed multiplier on an interval.
A nonzero multiplier needs the finite endpoint in the direction it prices. -/
def Interval.support (interval : Interval R) (y : R) : Option R :=
  if y = 0 then some 0
  else if 0 < y then interval.upper.map (y * ·)
  else interval.lower.map (y * ·)

theorem Interval.mul_le_of_support_eq_some (interval : Interval R) {x y cap : R}
    (hx : interval.Contains x) (hcap : interval.support y = some cap) : y * x ≤ cap := by
  by_cases hy0 : y = 0
  · subst y
    have hc : cap = 0 := by simpa [support] using hcap.symm
    simp [hc]
  by_cases hy : 0 < y
  · cases h : interval.upper with
    | none => simp [support, hy0, hy, h] at hcap
    | some u =>
      simp [support, hy0, hy, h] at hcap
      rw [← hcap]
      exact mul_le_mul_of_nonneg_left (by simpa [Contains, h] using hx.2) hy.le
  · cases h : interval.lower with
    | none => simp [support, hy0, hy, h] at hcap
    | some l =>
      simp [support, hy0, hy, h] at hcap
      rw [← hcap]
      exact mul_le_mul_of_nonpos_left (by simpa [Contains, h] using hx.1) (le_of_not_gt hy)

/-- Feasibility in the ordered scalar type of the problem. -/
def LinearProblem.Feasible (problem : LinearProblem I J R) (x : J → R) : Prop :=
  (∀ j, 0 ≤ x j) ∧
  (∀ i, (problem.rows i).Contains (multiply problem.matrix x i)) ∧
  (∑ j, x j) ≤ problem.massBudget

/-- A signed row multiplier, its row support bounds and a uniform residual bound. -/
structure UpperCertificate (I R : Type*) where
  multiplier : I → R
  rowCap : I → R
  residualBound : R

/-- The support budget plus the residual penalty. -/
def LinearProblem.dualBound (problem : LinearProblem I J R) (certificate : UpperCertificate I R) :
    R :=
  (∑ i, certificate.rowCap i) + problem.massBudget * certificate.residualBound

/-- The conditions checked on a certificate for a proposed upper bound. -/
def LinearProblem.ValidUpper (problem : LinearProblem I J R) (certificate : UpperCertificate I R)
    (bound : R) : Prop :=
  (∀ i, (problem.rows i).support (certificate.multiplier i) = some (certificate.rowCap i)) ∧
  0 ≤ certificate.residualBound ∧
  (∀ j, problem.objective j - transposeMultiply problem.matrix certificate.multiplier j
    ≤ certificate.residualBound) ∧
  problem.dualBound certificate ≤ bound

/-- Weak duality with an additive residual penalty, as in V13, §56.4, equation (17). -/
theorem LinearProblem.objective_le_of_dualResidual (problem : LinearProblem I J R)
    {x : J → R} (hx : problem.Feasible x) {y cap : I → R}
    (hcap : ∀ i, (problem.rows i).support (y i) = some (cap i))
    {d : R} (hd : 0 ≤ d)
    (hresidual : ∀ j, problem.objective j - transposeMultiply problem.matrix y j ≤ d) :
    dot problem.objective x ≤ (∑ i, cap i) + problem.massBudget * d := by
  calc
    dot problem.objective x ≤ dot (fun j => transposeMultiply problem.matrix y j + d) x := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp (hresidual j)) (hx.1 j)
    _ = dot y (multiply problem.matrix x) + d * ∑ j, x j := by
      rw [← dot_transposeMultiply]
      simp only [dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ i, cap i) + d * problem.massBudget := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        exact (problem.rows i).mul_le_of_support_eq_some (hx.2.1 i) (hcap i)
      · exact mul_le_mul_of_nonneg_left hx.2.2 hd
    _ = (∑ i, cap i) + problem.massBudget * d := by rw [mul_comm d]

/-- A valid upper certificate bounds the objective of every feasible point. -/
theorem LinearProblem.objective_le_of_validUpper (problem : LinearProblem I J R)
    {certificate : UpperCertificate I R} {bound : R} (hc : problem.ValidUpper certificate bound)
    {x : J → R} (hx : problem.Feasible x) : dot problem.objective x ≤ bound :=
  (problem.objective_le_of_dualResidual hx hc.1 hc.2.1 hc.2.2.1).trans hc.2.2.2

/-- Test the primal feasibility inequalities by exact rational arithmetic. -/
def LinearProblem.verifyFeasible (problem : LinearProblem I J ℚ) (x : J → ℚ) : Bool :=
  decide ((∀ j, 0 ≤ x j) ∧
    (∀ i, (problem.rows i).Contains (multiply problem.matrix x i)) ∧
    (∑ j, x j) ≤ problem.massBudget)

@[simp] theorem LinearProblem.verifyFeasible_eq_true (problem : LinearProblem I J ℚ) (x : J → ℚ) :
    problem.verifyFeasible x = true ↔ problem.Feasible x := by
  simp [verifyFeasible, Feasible]

/-- Test the dual certificate and the proposed upper bound by exact rational arithmetic. -/
def LinearProblem.verifyUpper (problem : LinearProblem I J ℚ) (certificate : UpperCertificate I ℚ)
    (bound : ℚ) : Bool :=
  decide ((∀ i, (problem.rows i).support (certificate.multiplier i) = some (certificate.rowCap i)) ∧
    0 ≤ certificate.residualBound ∧
    (∀ j, problem.objective j - transposeMultiply problem.matrix certificate.multiplier j
      ≤ certificate.residualBound) ∧
    problem.dualBound certificate ≤ bound)

@[simp] theorem LinearProblem.verifyUpper_eq_true (problem : LinearProblem I J ℚ)
    (certificate : UpperCertificate I ℚ) (bound : ℚ) :
    problem.verifyUpper certificate bound = true ↔ problem.ValidUpper certificate bound := by
  simp [verifyUpper, ValidUpper]

theorem LinearProblem.verifyUpper_sound (problem : LinearProblem I J ℚ)
    {certificate : UpperCertificate I ℚ} {bound : ℚ}
    (hc : problem.verifyUpper certificate bound = true) {x : J → ℚ}
    (hx : problem.Feasible x) : dot problem.objective x ≤ bound :=
  problem.objective_le_of_validUpper ((problem.verifyUpper_eq_true _ _).mp hc) hx

end DufetelleMath.Optimization
