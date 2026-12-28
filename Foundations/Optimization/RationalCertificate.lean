/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.LinearCertificate
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational certificates for real feasible vectors

A verifier works entirely over rationals. Coercion of its input and
certificate preserves the inequalities, so the accepted bound also applies
to real feasible vectors on the same interval constraints.
-/

open scoped BigOperators

namespace DufetelleMath.Optimization

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Cast just the finite endpoints; missing sides remain unbounded. -/
noncomputable def Interval.toReal (interval : Interval ℚ) : Interval ℝ :=
  ⟨interval.lower.map Rat.cast, interval.upper.map Rat.cast⟩

@[simp] theorem Interval.contains_toReal_cast (interval : Interval ℚ) (x : ℚ) :
    interval.toReal.Contains (x : ℝ) ↔ interval.Contains x := by
  rcases interval with ⟨l, u⟩
  cases l <;> cases u <;> simp [Interval.toReal, Interval.Contains]

theorem Interval.support_toReal (interval : Interval ℚ) (y : ℚ) :
    interval.toReal.support (y : ℝ) = (interval.support y).map Rat.cast := by
  by_cases hzero : y = 0
  · simp [Interval.support, hzero]
  by_cases hpos : 0 < y
  · cases hu : interval.upper <;> simp [Interval.toReal, Interval.support, hzero, hpos, hu]
  · cases hl : interval.lower <;> simp [Interval.toReal, Interval.support, hzero, hpos, hl]

/-- View the constraints and objective on real vectors. -/
noncomputable def LinearProblem.toReal (problem : LinearProblem I J ℚ) :
    LinearProblem I J ℝ where
  matrix i j := problem.matrix i j
  rows i := (problem.rows i).toReal
  objective j := problem.objective j
  massBudget := problem.massBudget

noncomputable def UpperCertificate.toReal (certificate : UpperCertificate I ℚ) :
    UpperCertificate I ℝ where
  multiplier i := certificate.multiplier i
  rowCap i := certificate.rowCap i
  residualBound := certificate.residualBound

omit [Fintype J] in
theorem LinearProblem.validUpper_toReal (problem : LinearProblem I J ℚ)
    {certificate : UpperCertificate I ℚ} {bound : ℚ} (h : problem.ValidUpper certificate bound) :
    problem.toReal.ValidUpper certificate.toReal (bound : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change (problem.rows i).toReal.support (certificate.multiplier i : ℝ) =
      some (certificate.rowCap i : ℝ)
    rw [Interval.support_toReal, h.1 i]
    rfl
  · exact Rat.cast_nonneg.mpr h.2.1
  · intro j
    change (problem.objective j : ℝ) - (∑ i,
      (problem.matrix i j : ℝ) * (certificate.multiplier i : ℝ)) ≤
      (certificate.residualBound : ℝ)
    have hj := h.2.2.1 j
    unfold transposeMultiply at hj
    exact_mod_cast hj
  · change (∑ i, (certificate.rowCap i : ℝ)) +
      (problem.massBudget : ℝ) * (certificate.residualBound : ℝ) ≤ (bound : ℝ)
    have hb := h.2.2.2
    unfold LinearProblem.dualBound at hb
    exact_mod_cast hb

/-- Acceptance by rational arithmetic bounds the objective on the real feasible set. -/
theorem LinearProblem.verifyUpper_sound_real (problem : LinearProblem I J ℚ)
    {certificate : UpperCertificate I ℚ} {bound : ℚ}
    (hc : problem.verifyUpper certificate bound = true) {x : J → ℝ}
    (hx : problem.toReal.Feasible x) : dot problem.toReal.objective x ≤ (bound : ℝ) :=
  problem.toReal.objective_le_of_validUpper
    (problem.validUpper_toReal ((problem.verifyUpper_eq_true _ _).mp hc)) hx

end DufetelleMath.Optimization
