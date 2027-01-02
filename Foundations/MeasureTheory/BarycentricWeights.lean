/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-point realization of a mass and a first moment

The construction reconstructs every terminal cell between its lower endpoint
and a common point chosen from the finite collection of live barycentres.
This module proves the local construction with those two points as inputs,
including the degenerate case when they coincide.
-/

namespace DufetelleMath.MeasureTheory

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Mass assigned to the upper node. Coincident nodes use only the lower atom. -/
def upperAtomMass (lower upper mass moment : R) : R :=
  if lower = upper then 0 else (moment - lower * mass) / (upper - lower)

/-- Mass assigned to the lower node. -/
def lowerAtomMass (lower upper mass moment : R) : R :=
  mass - upperAtomMass lower upper mass moment

theorem upperAtomMass_nonneg {lower upper mass moment : R} (horder : lower ≤ upper)
    (hlo : lower * mass ≤ moment) : 0 ≤ upperAtomMass lower upper mass moment := by
  by_cases h : lower = upper
  · simp [upperAtomMass, h]
  · have hpos : 0 < upper - lower := sub_pos.mpr (lt_of_le_of_ne horder h)
    simpa [upperAtomMass, h] using div_nonneg (sub_nonneg.mpr hlo) hpos.le

theorem lowerAtomMass_nonneg {lower upper mass moment : R} (horder : lower ≤ upper)
    (hmass : 0 ≤ mass) (hhi : moment ≤ upper * mass) :
    0 ≤ lowerAtomMass lower upper mass moment := by
  by_cases h : lower = upper
  · simpa [lowerAtomMass, upperAtomMass, h] using hmass
  · have hpos : 0 < upper - lower := sub_pos.mpr (lt_of_le_of_ne horder h)
    rw [lowerAtomMass, sub_nonneg, upperAtomMass, ite_eq_right h, div_le_iff₀ hpos]
    calc
      moment - lower * mass ≤ upper * mass - lower * mass := sub_le_sub_right hhi _
      _ = mass * (upper - lower) := by ring

omit [IsStrictOrderedRing R] in
/-- The two masses sum to the original mass, including empty cells. -/
theorem atomMass_sum (lower upper mass moment : R) :
    lowerAtomMass lower upper mass moment + upperAtomMass lower upper mass moment = mass := by
  simp [lowerAtomMass]

omit [IsStrictOrderedRing R] in
/-- The weights reproduce the original first moment exactly. -/
theorem atomMass_moment {lower upper mass moment : R}
    (hlo : lower * mass ≤ moment) (hhi : moment ≤ upper * mass) :
    lower * lowerAtomMass lower upper mass moment + upper * upperAtomMass lower upper mass moment =
      moment := by
  by_cases h : lower = upper
  · subst upper
    simp [lowerAtomMass, upperAtomMass, le_antisymm hlo hhi]
  · have hnz : upper - lower ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [lowerAtomMass, upperAtomMass, ite_eq_right h]
    field_simp
    ring

omit [IsStrictOrderedRing R] in
/-- The common upper node splits an aggregate cell by a rule linear in
the mass and first moment. This keeps two reconstructed terminal marginals
equal when their aggregate masses and first moments agree. -/
theorem upperAtomMass_add (lower upper n₁ n₂ z₁ z₂ : R) :
    upperAtomMass lower upper (n₁ + n₂) (z₁ + z₂) =
      upperAtomMass lower upper n₁ z₁ + upperAtomMass lower upper n₂ z₂ := by
  by_cases h : lower = upper
  · simp [upperAtomMass, h]
  · simp only [upperAtomMass, ite_eq_right h]
    rw [← add_div]
    congr 1
    ring

end DufetelleMath.MeasureTheory
