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

/-- Test a finite interval or an unbounded interval with the given lower endpoint. -/
def AffineLine.verifyFrom (line : AffineLine ℚ) (lower : ℚ) (upper : Option ℚ) : Bool :=
  match upper with
  | none => line.verifyIci lower
  | some u => line.verifyIcc lower u

theorem AffineLine.verifyFrom_sound (line : AffineLine ℚ) {lower : ℚ} {upper : Option ℚ}
    (h : line.verifyFrom lower upper = true) {x : ℝ} (hlo : (lower : ℝ) ≤ x)
    (hup : ∀ u ∈ upper, x ≤ (u : ℝ)) : 0 ≤ line.toReal.eval x := by
  cases upper with
  | none => exact line.verifyIci_sound h hlo
  | some u => exact line.verifyIcc_sound h ⟨hlo, hup u (by simp)⟩

private def AffineLine.shift (line : AffineLine ℚ) (c : ℚ) : AffineLine ℚ :=
  ⟨line.slope, line.intercept + c⟩

private theorem AffineLine.shift_toReal_eval (line : AffineLine ℚ) (c : ℚ) (x : ℝ) :
    (line.shift c).toReal.eval x = line.toReal.eval x + c := by
  simp [shift, toReal, eval, add_assoc]

/-- Test separable affine domination using one split of the constant.
A missing upper endpoint requires checking the slope of that tail. -/
def AffineLine.verifySeparable (left right : AffineLine ℚ) (xlo ylo split : ℚ)
    (xup yup : Option ℚ) : Bool :=
  (left.shift (-split)).verifyFrom xlo xup && (right.shift split).verifyFrom ylo yup

theorem AffineLine.verifySeparable_sound {left right : AffineLine ℚ} {xlo ylo split : ℚ}
    {xup yup : Option ℚ} (h : left.verifySeparable right xlo ylo split xup yup = true)
    {x y : ℝ} (hxlo : (xlo : ℝ) ≤ x) (hxup : ∀ u ∈ xup, x ≤ (u : ℝ))
    (hylo : (ylo : ℝ) ≤ y) (hyup : ∀ u ∈ yup, y ≤ (u : ℝ)) :
    0 ≤ left.toReal.eval x + right.toReal.eval y := by
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
  have hx' := (left.shift (-split)).verifyFrom_sound hx hxlo hxup
  have hy' := (right.shift split).verifyFrom_sound hy hylo hyup
  rw [shift_toReal_eval, Rat.cast_neg] at hx'
  rw [shift_toReal_eval] at hy'
  have hl : (split : ℝ) ≤ left.toReal.eval x :=
    sub_nonneg.mp (by simpa [sub_eq_add_neg] using hx')
  have hr : -(split : ℝ) ≤ right.toReal.eval y :=
    sub_nonneg.mp (by simpa [sub_eq_add_neg] using hy')
  simpa using add_le_add hl hr

end DufetelleMath.Optimization
