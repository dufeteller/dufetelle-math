/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ButterflyIndependentValue

/-! Concrete affine pieces of the two elementary threshold contracts. -/

namespace DufetelleMath.MathematicalFinance.ButterflyColumns.CellBreakpoint

open DufetelleMath.MeasureTheory

/-- The undiscounted digital or put at its threshold. The digital pays at equality. -/
noncomputable def payoff (kind : CellBreakpoint) (z x : ℝ) : ℝ :=
  match kind with
  | .jump h => if z ≤ x then h else 0
  | .put h => h * putPayoff z x

/-- Subtract the chord through the two true endpoint payoffs. -/
noncomputable def residual (kind : CellBreakpoint) (l z r x : ℝ) : ℝ :=
  kind.payoff z x - (lowerAtomMass l r 1 x * kind.payoff z l + upperAtomMass l r 1 x * kind.payoff z r)

/-- The first piece ends at the left limit at the threshold. -/
theorem residual_left (kind : CellBreakpoint) {l z r x : ℝ} (hl : l < z) (hr : z < r)
    (hx : x < z) :
    kind.residual l z r x = upperAtomMass l z 1 x * kind.reward (z - l) (r - z) false := by
  have hw : l < r := hl.trans hr
  have he : z - l + (r - z) = r - l := by ring
  cases kind with
  | jump h =>
    simp [residual, payoff, reward, upperAtomMass, not_le.mpr hl, not_le.mpr hx, hr.le, hw.ne, hl.ne, he]
    field_simp [sub_ne_zero.mpr hw.ne', sub_ne_zero.mpr hl.ne']
  | put h =>
    simp [residual, payoff, reward, putPayoff, lowerAtomMass, upperAtomMass, hw.ne, hl.ne, he,
      max_eq_left (sub_nonneg.mpr hx.le), max_eq_left (sub_nonneg.mpr hl.le),
      max_eq_right (sub_nonpos.mpr hr.le)]
    field_simp [sub_ne_zero.mpr hw.ne', sub_ne_zero.mpr hl.ne']
    ring

/-- The second piece starts at the true payoff at the threshold. -/
theorem residual_right (kind : CellBreakpoint) {l z r x : ℝ} (hl : l < z) (hr : z < r)
    (hx : z ≤ x) :
    kind.residual l z r x = lowerAtomMass z r 1 x * kind.reward (z - l) (r - z) true := by
  have hw : l < r := hl.trans hr
  have he : z - l + (r - z) = r - l := by ring
  cases kind with
  | jump h =>
    simp [residual, payoff, reward, lowerAtomMass, upperAtomMass, not_le.mpr hl, hx, hr.le, hw.ne, hr.ne, he]
    field_simp [sub_ne_zero.mpr hw.ne', sub_ne_zero.mpr hr.ne']
    ring
  | put h =>
    simp [residual, payoff, reward, putPayoff, lowerAtomMass, upperAtomMass, hw.ne, hr.ne, he,
      max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hl.le),
      max_eq_right (sub_nonpos.mpr hr.le)]
    field_simp [sub_ne_zero.mpr hw.ne', sub_ne_zero.mpr hr.ne']
    ring

end DufetelleMath.MathematicalFinance.ButterflyColumns.CellBreakpoint
