/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! An exact rational certificate for the one-day radius in Proposition 26.1. -/

namespace DufetelleMath.MathematicalFinance

/-- Rational inputs and square root witnesses for one fixing interval. -/
structure SquaredReturnDailyBudget where
  meanVariance : ℚ
  localSpread : ℚ
  factorVariance : ℚ
  sqrtMeanUpper : ℚ
  sqrtDispersionUpper : ℚ
  deriving DecidableEq, Repr

namespace SquaredReturnDailyBudget

/-- The bound on squared relative instantaneous dispersion. -/
def dispersionSq (b : SquaredReturnDailyBudget) : ℚ :=
  b.localSpread^2 + (1+b.localSpread)^2 * b.factorVariance

/-- The bound on integrated realized variance standard deviation. -/
def integratedStddevUpper (b : SquaredReturnDailyBudget) : ℚ :=
  b.meanVariance * b.sqrtDispersionUpper

/-- The rational radius computed from the two upper square roots. -/
def radiusUpper (b : SquaredReturnDailyBudget) : ℚ :=
  b.sqrtMeanUpper * b.integratedStddevUpper + b.integratedStddevUpper^2 / 8

/-- The midpoint of the resulting rational interval. -/
def midpoint (b : SquaredReturnDailyBudget) : ℚ :=
  b.meanVariance + b.meanVariance^2 / 4 + b.integratedStddevUpper^2 / 8

/-- The verifier checks signs and the two squared upper bounds. -/
def verify (b : SquaredReturnDailyBudget) : Bool :=
  decide (0 ≤ b.meanVariance ∧ 0 ≤ b.localSpread ∧ 0 ≤ b.factorVariance ∧
    0 ≤ b.sqrtMeanUpper ∧ 0 ≤ b.sqrtDispersionUpper ∧
    b.meanVariance ≤ b.sqrtMeanUpper^2 ∧ b.dispersionSq ≤ b.sqrtDispersionUpper^2)

/-- The accepted square-root bounds dominate the corresponding real values. -/
theorem verify_sound (b : SquaredReturnDailyBudget) (hb : b.verify = true) :
    0 ≤ (b.meanVariance : ℝ) ∧ 0 ≤ (b.integratedStddevUpper : ℝ) ∧
      Real.sqrt (b.meanVariance : ℝ) ≤ (b.sqrtMeanUpper : ℝ) ∧
      (b.meanVariance : ℝ) * Real.sqrt (b.dispersionSq : ℝ) ≤ (b.integratedStddevUpper : ℝ) := by
  obtain ⟨hU,_,_,hsU,hsD,hU₂,hD₂⟩ := of_decide_eq_true hb
  have hU₀ : 0 ≤ (b.meanVariance : ℝ) := by exact_mod_cast hU
  have hsU₀ : 0 ≤ (b.sqrtMeanUpper : ℝ) := by exact_mod_cast hsU
  have hsD₀ : 0 ≤ (b.sqrtDispersionUpper : ℝ) := by exact_mod_cast hsD
  have hU' : Real.sqrt (b.meanVariance : ℝ) ≤ (b.sqrtMeanUpper : ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨hsU₀,by exact_mod_cast hU₂⟩)
  have hD' : Real.sqrt (b.dispersionSq : ℝ) ≤ (b.sqrtDispersionUpper : ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨hsD₀,by exact_mod_cast hD₂⟩)
  refine ⟨hU₀,?_,hU',?_⟩
  · simpa only [integratedStddevUpper,Rat.cast_mul] using mul_nonneg hU₀ hsD₀
  · simpa only [integratedStddevUpper,Rat.cast_mul] using mul_le_mul_of_nonneg_left hD' hU₀

/-- The two-sided squared-return envelope lies within the certified
rational midpoint and radius. -/
theorem interval_of_verify (b : SquaredReturnDailyBudget) (hb : b.verify = true)
    {D R : ℝ} (hD₀ : 0 ≤ D)
    (hD : D ≤ (b.meanVariance : ℝ) * Real.sqrt (b.dispersionSq : ℝ))
    (hl : (b.meanVariance : ℝ) + (b.meanVariance : ℝ)^2 / 4 -
      Real.sqrt (b.meanVariance : ℝ) * D ≤ R)
    (hr : R ≤ (b.meanVariance : ℝ) + (b.meanVariance : ℝ)^2 / 4 +
      Real.sqrt (b.meanVariance : ℝ) * D + D^2 / 4) :
    (b.midpoint : ℝ) - (b.radiusUpper : ℝ) ≤ R ∧ R ≤ (b.midpoint : ℝ) + (b.radiusUpper : ℝ) := by
  obtain ⟨_,hDsup,hU,hDlim⟩ := b.verify_sound hb
  have hD' := hD.trans hDlim
  have hprod := mul_le_mul hU hD' hD₀ ((Real.sqrt_nonneg _).trans hU)
  have hpow := pow_le_pow_left₀ hD₀ hD' 2
  push_cast [midpoint,radiusUpper]
  constructor
  · linarith only [hl,hprod]
  · linarith only [hr,hprod,hpow]

end SquaredReturnDailyBudget

/-- Grouped calendar certificate. All days in a block use the same certified
variance bounds, and the expected number of fixing intervals is explicit. -/
structure SquaredReturnBudgetBlock where
  fixings : ℕ
  daily : SquaredReturnDailyBudget
  deriving DecidableEq, Repr

def squaredReturnCalendarRadius {n : ℕ} (b : Fin n → SquaredReturnBudgetBlock) : ℚ :=
  ∑ i, (b i).fixings * (b i).daily.radiusUpper

def squaredReturnCalendarMidpoint {n : ℕ} (b : Fin n → SquaredReturnBudgetBlock) : ℚ :=
  ∑ i, (b i).fixings * (b i).daily.midpoint

/-- Check every block and the rational bound on the combined radius. -/
def verifySquaredReturnCalendar {n : ℕ}
    (b : Fin n → SquaredReturnBudgetBlock) (fixings : ℕ) (radius : ℚ) : Bool :=
  decide ((∀ i, (b i).daily.verify = true) ∧ (∑ i, (b i).fixings) = fixings ∧
    squaredReturnCalendarRadius b ≤ radius)

/-- Accepted grouped radii bound the accumulated price. The price input
is the average expected squared return in each block. -/
theorem verifySquaredReturnCalendar_sound {n : ℕ} (b : Fin n → SquaredReturnBudgetBlock)
    (fixings : ℕ) (radius : ℚ) (hb : verifySquaredReturnCalendar b fixings radius = true)
    (price : Fin n → ℝ)
    (h :
      ∀ i, ((b i).daily.midpoint : ℝ) - ((b i).daily.radiusUpper : ℝ) ≤ price i ∧
        price i ≤ ((b i).daily.midpoint : ℝ) + ((b i).daily.radiusUpper : ℝ)) :
    (squaredReturnCalendarMidpoint b : ℝ) - (radius : ℝ) ≤
      ∑ i, ((b i).fixings : ℝ) * price i ∧
      (∑ i, ((b i).fixings : ℝ) * price i) ≤ (squaredReturnCalendarMidpoint b : ℝ) + (radius : ℝ) := by
  have hv := of_decide_eq_true hb
  have hr : (squaredReturnCalendarRadius b : ℝ) ≤ (radius : ℝ) := by exact_mod_cast hv.2.2
  have hl (i : Fin n) := mul_le_mul_of_nonneg_left (h i).1 (Nat.cast_nonneg (b i).fixings)
  have hu (i : Fin n) := mul_le_mul_of_nonneg_left (h i).2 (Nat.cast_nonneg (b i).fixings)
  constructor
  · refine (sub_le_sub_left hr _).trans ?_
    simpa only [squaredReturnCalendarMidpoint, squaredReturnCalendarRadius, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast, ← Finset.sum_sub_distrib, ← mul_sub] using Finset.sum_le_sum (fun i _ => hl i)
  · refine le_trans ?_ (add_le_add (le_refl (squaredReturnCalendarMidpoint b : ℝ)) hr)
    simpa only [squaredReturnCalendarMidpoint, squaredReturnCalendarRadius, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast, ← Finset.sum_add_distrib, ← mul_add] using Finset.sum_le_sum (fun i _ => hu i)

end DufetelleMath.MathematicalFinance
