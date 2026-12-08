import DufetelleMath.MathematicalFinance.OneFixingRationalMarket
import DufetelleMath.MathematicalFinance.ThresholdPayoff
import Foundations.Optimization.AffineDomination

/-! Piecewise affine one-fixing contracts with digitals and genuine point atoms. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization
open RationalOneFixingMarket (putRat cast_putRat)

/-- Finite contract in units of payment at the sole fixing. -/
structure RationalTerminalPayoff (U V W : Type*) where
  cash : ℚ
  putStrike : U → ℚ
  putWeight : U → ℚ
  digitalStrike : V → ℚ
  digitalWeight : V → ℚ
  atomTarget : W → ℚ
  atomWeight : W → ℚ

namespace RationalTerminalPayoff

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
  (book : RationalTerminalPayoff U V W)

/-- Exact contract price at a point, including right-inclusive jumps and atoms. -/
def valueRat (x : ℚ) : ℚ :=
  book.cash + (∑ k, book.putWeight k * putRat (book.putStrike k) x) +
    (∑ k, if book.digitalStrike k ≤ x then book.digitalWeight k else 0) +
    (∑ k, if book.atomTarget k = x then book.atomWeight k else 0)

/-- Physical contract at a real terminal price. -/
noncomputable def value (x : ℝ) : ℝ :=
  (book.cash : ℝ) + (∑ k, (book.putWeight k : ℝ) * putPayoff (book.putStrike k : ℝ) x) +
    (∑ k, if (book.digitalStrike k : ℝ) ≤ x then (book.digitalWeight k : ℝ) else 0) +
    (∑ k, if (book.atomTarget k : ℝ) = x then (book.atomWeight k : ℝ) else 0)

@[simp] theorem cast_valueRat (x : ℚ) : (book.valueRat x : ℝ) = book.value (x : ℝ) := by
  have hd (k : V) : ((if book.digitalStrike k ≤ x then book.digitalWeight k else 0 : ℚ) : ℝ) =
      if (book.digitalStrike k : ℝ) ≤ (x : ℝ) then (book.digitalWeight k : ℝ) else 0 := by
    by_cases h : book.digitalStrike k ≤ x <;> simp [h]
  have ha (k : W) : ((if book.atomTarget k = x then book.atomWeight k else 0 : ℚ) : ℝ) =
      if (book.atomTarget k : ℝ) = (x : ℝ) then (book.atomWeight k : ℝ) else 0 := by
    by_cases h : book.atomTarget k = x <;> simp [h]
  simp [valueRat, value, hd, ha]

/-- Strike and payoff jumps must be resolved by each cell of the grid. -/
def verifyCuts (cell : HalfOpenCell ℚ) : Bool :=
  decide ((∀ k, cell.verifyThreshold (book.putStrike k) = true) ∧
    (∀ k, cell.verifyThreshold (book.digitalStrike k) = true) ∧
    (∀ k, cell.verifyThreshold (book.atomTarget k) = true))

/-- Affine contributions inside a cell. Atom values are tested separately
at its exact left endpoint. -/
def openLine (cell : HalfOpenCell ℚ) : AffineLine ℚ where
  slope := ∑ k, if book.putStrike k ≤ cell.lower then 0 else -book.putWeight k
  intercept := book.cash + (∑ k, if book.putStrike k ≤ cell.lower then 0 else book.putWeight k * book.putStrike k) +
    (∑ k, if book.digitalStrike k ≤ cell.lower then book.digitalWeight k else 0)

/-- The actual contract is its affine open piece away from the node. -/
theorem openLine_sound (cell : HalfOpenCell ℚ) (hc : book.verifyCuts cell = true) {x : ℝ}
    (hx : x ∈ cell.toReal) (hleft : (cell.lower : ℝ) < x) :
    (book.openLine cell).toReal.eval x = book.value x := by
  have h : (∀ k, cell.verifyThreshold (book.putStrike k) = true) ∧
      (∀ k, cell.verifyThreshold (book.digitalStrike k) = true) ∧
      (∀ k, cell.verifyThreshold (book.atomTarget k) = true) := of_decide_eq_true hc
  have hp (k : U) : (book.putWeight k : ℝ) * putPayoff (book.putStrike k : ℝ) x =
      (if book.putStrike k ≤ cell.lower then 0 else -(book.putWeight k : ℝ)) * x +
        (if book.putStrike k ≤ cell.lower then 0 else (book.putWeight k : ℝ) * (book.putStrike k : ℝ)) := by
    have hb := HalfOpenCell.threshold_of_verifyThreshold (h.1 k) hx
    by_cases hk : book.putStrike k ≤ cell.lower
    · simp [hk, putPayoff, max_eq_right (sub_nonpos.mpr (hb.mpr hk))]
    · have hn : x ≤ (book.putStrike k : ℝ) := (lt_of_not_ge fun he => hk (hb.mp he)).le
      rw [putPayoff, max_eq_left (sub_nonneg.mpr hn)]
      simp [hk, mul_sub]
      ring
  have hd (k : V) : ((if book.digitalStrike k ≤ cell.lower then book.digitalWeight k else 0 : ℚ) : ℝ) =
      if (book.digitalStrike k : ℝ) ≤ x then (book.digitalWeight k : ℝ) else 0 := by
    have he := HalfOpenCell.threshold_of_verifyThreshold (h.2.1 k) hx
    by_cases hk : book.digitalStrike k ≤ cell.lower <;> simp [hk, he]
  have ha (k : W) : (book.atomTarget k : ℝ) ≠ x := by
    intro hk
    have hb := HalfOpenCell.threshold_of_verifyThreshold (h.2.2 k) hx
    have hu : (book.atomTarget k : ℝ) ≤ (cell.lower : ℝ) := Rat.cast_le.mpr (hb.mp hk.le)
    exact (not_le_of_gt hleft) (hk ▸ hu)
  have hsl (k : U) : ((if book.putStrike k ≤ cell.lower then 0 else -book.putWeight k : ℚ) : ℝ) =
      if book.putStrike k ≤ cell.lower then 0 else -(book.putWeight k : ℝ) := by
    by_cases hk : book.putStrike k ≤ cell.lower <;> simp [hk]
  have hin (k : U) : ((if book.putStrike k ≤ cell.lower then 0 else book.putWeight k * book.putStrike k : ℚ) : ℝ) =
      if book.putStrike k ≤ cell.lower then 0 else (book.putWeight k : ℝ) * (book.putStrike k : ℝ) := by
    by_cases hk : book.putStrike k ≤ cell.lower <;> simp [hk]
  simp only [openLine, AffineLine.toReal, AffineLine.eval, value, Rat.cast_add, Rat.cast_sum,
    hsl, hin, hd, ha, ite_false, Finset.sum_const_zero, add_zero, hp, Finset.sum_add_distrib, Finset.sum_mul]
  ring

/-- Finite put, digital and atom portfolios are Borel measurable. -/
theorem measurable_value : Measurable book.value := by
  have hp (k : U) : Measurable (fun x : ℝ => (book.putWeight k : ℝ) * putPayoff (book.putStrike k : ℝ) x) := by
    unfold putPayoff
    fun_prop
  have hd (k : V) : Measurable (fun x : ℝ => if (book.digitalStrike k : ℝ) ≤ x then
      (book.digitalWeight k : ℝ) else 0) := measurable_const.ite measurableSet_Ici measurable_const
  have ha (k : W) : Measurable (fun x : ℝ => if (book.atomTarget k : ℝ) = x then
      (book.atomWeight k : ℝ) else 0) := by
    have hset : {x : ℝ | (book.atomTarget k : ℝ) = x} = {(book.atomTarget k : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_comm]
    exact measurable_const.ite (hset ▸ measurableSet_singleton _) measurable_const
  unfold value
  exact (((measurable_const.add (Finset.measurable_sum _ fun k _ => hp k)).add
    (Finset.measurable_sum _ fun k _ => hd k)).add (Finset.measurable_sum _ fun k _ => ha k))

/-- A common payoff bound on the physical half-line. -/
noncomputable def absBound : ℝ :=
  |(book.cash : ℝ)| + (∑ k, |(book.putWeight k : ℝ)| * max (book.putStrike k : ℝ) 0) +
    (∑ k, |(book.digitalWeight k : ℝ)|) + (∑ k, |(book.atomWeight k : ℝ)|)

theorem abs_value_le (x : ℝ) (hx : 0 ≤ x) : |book.value x| ≤ book.absBound := by
  have hp (k : U) : |(book.putWeight k : ℝ) * putPayoff (book.putStrike k : ℝ) x| ≤
      |(book.putWeight k : ℝ)| * max (book.putStrike k : ℝ) 0 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ putPayoff (book.putStrike k : ℝ) x from le_max_right _ _)]
    exact mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_self _ hx)) (abs_nonneg _)
  have hd (k : V) : |(if (book.digitalStrike k : ℝ) ≤ x then (book.digitalWeight k : ℝ) else 0)| ≤
      |(book.digitalWeight k : ℝ)| := by split <;> simp
  have ha (k : W) : |(if (book.atomTarget k : ℝ) = x then (book.atomWeight k : ℝ) else 0)| ≤
      |(book.atomWeight k : ℝ)| := by split <;> simp
  unfold value absBound
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    · exact (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => hp k)))
    · exact Finset.sum_le_sum fun k _ => hd k
  · exact Finset.sum_le_sum fun k _ => ha k

end RationalTerminalPayoff

end DufetelleMath.MathematicalFinance
