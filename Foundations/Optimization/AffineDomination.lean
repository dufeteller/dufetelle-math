import Foundations.Optimization.RationalCertificate
import Mathlib.Order.Interval.Set.Basic

/-!
# Affine domination on intervals and rays

The endpoint tests are sufficient over the entire interval, or over the
entire right ray. These are local ingredients for the piecewise
semi-static domination of V13, §56.4, equation (18).
-/

namespace DufetelleMath.Optimization

/-- An affine function represented by its slope and intercept. -/
structure AffineLine (R : Type*) where
  slope : R
  intercept : R

def AffineLine.eval {R : Type*} [Mul R] [Add R] (line : AffineLine R) (x : R) : R :=
  line.slope * x + line.intercept

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem AffineLine.nonneg_on_Icc (line : AffineLine R) {l r : R}
    (hl : 0 ≤ line.eval l) (hr : 0 ≤ line.eval r) {x : R} (hx : x ∈ Set.Icc l r) :
    0 ≤ line.eval x := by
  by_cases hs : 0 ≤ line.slope
  · exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx.1 hs) _)
  · exact hr.trans (add_le_add_left (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hs)) _)

theorem AffineLine.nonneg_on_Ici (line : AffineLine R) {l : R}
    (hl : 0 ≤ line.eval l) (hs : 0 ≤ line.slope) {x : R} (hx : x ∈ Set.Ici l) :
    0 ≤ line.eval x :=
  hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hs) _)

/-- Check affine domination at both finite endpoints. -/
def AffineLine.verifyIcc (line : AffineLine ℚ) (l r : ℚ) : Bool :=
  decide (l ≤ r ∧ 0 ≤ line.eval l ∧ 0 ≤ line.eval r)

/-- Check the finite endpoint and the tail slope. -/
def AffineLine.verifyIci (line : AffineLine ℚ) (l : ℚ) : Bool :=
  decide (0 ≤ line.eval l ∧ 0 ≤ line.slope)

noncomputable def AffineLine.toReal (line : AffineLine ℚ) : AffineLine ℝ :=
  ⟨line.slope, line.intercept⟩

@[simp] theorem AffineLine.eval_toReal_cast (line : AffineLine ℚ) (x : ℚ) :
    line.toReal.eval (x : ℝ) = (line.eval x : ℝ) := by
  simp [toReal, eval]

theorem AffineLine.verifyIcc_sound (line : AffineLine ℚ) {l r : ℚ}
    (h : line.verifyIcc l r = true) {x : ℝ} (hx : x ∈ Set.Icc (l : ℝ) (r : ℝ)) :
    0 ≤ line.toReal.eval x := by
  have hc : l ≤ r ∧ 0 ≤ line.eval l ∧ 0 ≤ line.eval r := of_decide_eq_true h
  apply line.toReal.nonneg_on_Icc _ _ hx
  · rw [eval_toReal_cast]
    exact Rat.cast_nonneg.mpr hc.2.1
  · rw [eval_toReal_cast]
    exact Rat.cast_nonneg.mpr hc.2.2

theorem AffineLine.verifyIci_sound (line : AffineLine ℚ) {l : ℚ}
    (h : line.verifyIci l = true) {x : ℝ} (hx : x ∈ Set.Ici (l : ℝ)) :
    0 ≤ line.toReal.eval x := by
  have hc : 0 ≤ line.eval l ∧ 0 ≤ line.slope := of_decide_eq_true h
  apply line.toReal.nonneg_on_Ici _ _ hx
  · rw [eval_toReal_cast]
    exact Rat.cast_nonneg.mpr hc.1
  · exact Rat.cast_nonneg.mpr hc.2

end DufetelleMath.Optimization
