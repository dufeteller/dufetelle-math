/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SquaredReturnBudgetVerifier
import DufetelleMath.MathematicalFinance.SquaredReturnFactorBudgets

/-! Exact replay of the twelve radius bounds printed in Section 26. -/

namespace DufetelleMath.MathematicalFinance

private def marketShock (i : Fin 3) : ℚ := ![0,1/10,-1/10] i

private def boundedFactorVariance : ℚ := ((51/50 : ℚ) - 49/50)^2 / (4*(51/50)*(49/50))

private def gammaProduct : ℚ := (3/(12:ℚ)^2 + 6/(12:ℚ)^3) * ((12:ℚ)^4 / (11*10*9*8))

private def factorVariance (family : Fin 4) : ℚ :=
  ![boundedFactorVariance,4419353655/1000000000000,2957211488445/1000000000000,252262489555/1000000000000] family

private def factorProduct (family : Fin 4) : ℚ :=
  ![boundedFactorVariance^2,squaredReturnExpOUProductUpper (1/400),
    squaredReturnExpOUProductUpper (1/4),gammaProduct] family

private def factorRootValid (family : Fin 4) : Bool :=
  decide (0 ≤ factorVariance family ∧ factorProduct family ≤ (factorVariance family)^2)

private def fixingCount (block : Fin 3) : ℕ := ![21,105,126] block

private def dailyMean (market block : Fin 3) : ℚ :=
  (if block = 2 then (1-marketShock market/2)/25 else (1+marketShock market)/25) / 252

private def dailySpread (market block : Fin 3) : ℚ :=
  if block = 0 then 0 else (1+marketShock market)/20

private def rootWitnesses (factor : Fin 4) (market block : Fin 3) : ℚ × ℚ :=
  ![
    ![![(12598815767,20004001201),(12598815767,54232614455),(12598815767,54232614455)],
      ![(13213749453,20004001201),(13213749453,58910000470),(12279806627,58910000470)],
      ![(11952286094,20004001201),(11952286094,49618391691),(12909944488,49618391691)]],
    ![![(12598815767,66478219404),(12598815767,85862316558),(12598815767,85862316558)],
      ![(13213749453,66478219404),(13213749453,89128284523),(12279806627,89128284523)],
      ![(11952286094,66478219404),(11952286094,82771037659),(12909944488,82771037659)]],
    ![![(12598815767,1719654467748),(12598815767,1806329334870),(12598815767,1806329334870)],
      ![(13213749453,1719654467748),(13213749453,1815068956522),(12279806627,1815068956522)],
      ![(11952286094,1719654467748),(11952286094,1797602257361),(12909944488,1797602257361)]],
    ![![(12598815767,502257393729),(12598815767,529735211908),(12598815767,529735211908)],
      ![(13213749453,502257393729),(13213749453,532728314845),(12279806627,532728314845)],
      ![(11952286094,502257393729),(11952286094,526784533901),(12909944488,526784533901)]]
  ] factor market block

/-- Three homogeneous groups cover the 252 fixing intervals of each
published factor and market case. -/
def publishedSquaredReturnCalendar (factor : Fin 4) (market block : Fin 3) : SquaredReturnBudgetBlock where
  fixings := fixingCount block
  daily :=
    { meanVariance := dailyMean market block
      localSpread := dailySpread market block
      factorVariance := factorVariance factor
      sqrtMeanUpper := (rootWitnesses factor market block).1 / 1000000000000
      sqrtDispersionUpper := (rootWitnesses factor market block).2 / 1000000000000 }

/-- Radius in payment units. The printed table uses basis points. -/
def publishedSquaredReturnRadius (factor : Fin 4) (market : Fin 3) : ℚ :=
  (![![2591,2900,2308],![4247,4562,3968],![90924,94925,87374],![26604,27793,25549]]
    factor market : ℚ) / 100000000

/-- Check the factor moment bound and all the calendar square-root and
radius certificates for one published cell. -/
def verifyPublishedSquaredReturnCalendar (factor : Fin 4) (market : Fin 3) : Bool :=
  factorRootValid factor &&
    verifySquaredReturnCalendar (publishedSquaredReturnCalendar factor market) 252
      (publishedSquaredReturnRadius factor market)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
/-- All twelve published radii pass the exact rational verifier. -/
theorem verifyPublishedSquaredReturnCalendar_all (factor : Fin 4) (market : Fin 3) :
    verifyPublishedSquaredReturnCalendar factor market = true := by
  fin_cases factor <;> fin_cases market <;> decide +kernel

set_option maxRecDepth 15000 in
/-- The same certificate rejects a radius of zero in the base market. -/
theorem publishedSquaredReturnCalendar_rejects_zero_radius :
    verifySquaredReturnCalendar (publishedSquaredReturnCalendar 0 0) 252 0 = false := by decide +kernel

set_option maxRecDepth 15000 in
/-- The accepted radius uses exactly the published fixing count. -/
theorem publishedSquaredReturnCalendar_rejects_wrong_count :
    verifySquaredReturnCalendar (publishedSquaredReturnCalendar 0 0) 251
      (publishedSquaredReturnRadius 0 0) = false := by decide +kernel

/-- The normalized-variance bounds printed for the four factor classes. -/
noncomputable def squaredReturnPrintedFactorBudget (factor : Fin 4) : ℝ :=
  let expOU (z : ℚ) := Real.sqrt
    ((Real.exp (6*(z : ℝ)) - 4*Real.exp (3*(z : ℝ)) + 6*Real.exp (z : ℝ) - 3) *
      Real.exp (10*(z : ℝ)))
  ![(boundedFactorVariance : ℝ), expOU (1/400), expOU (1/4), Real.sqrt (gammaProduct : ℝ)] factor

private theorem expOU_checkedFactorBound (z : ℚ) (hz : 0 ≤ z) (hz' : z ≤ 2/5) (v : ℚ)
    (hv : 0 ≤ v) (hprod : squaredReturnExpOUProductUpper z ≤ v^2) :
    Real.sqrt ((Real.exp (6*(z : ℝ)) - 4*Real.exp (3*(z : ℝ)) +
      6*Real.exp (z : ℝ) - 3) * Real.exp (10*(z : ℝ))) ≤ (v : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by exact_mod_cast hv,(expOUMomentProduct_le_rational z hz hz').trans ?_⟩
  exact_mod_cast hprod

set_option maxRecDepth 15000 in
/-- The rational factor budgets dominate the bounded, exp–OU and gamma
moment expressions used in the printed scenarios. -/
theorem squaredReturnPrintedFactorBudget_le_verified (factor : Fin 4) :
    squaredReturnPrintedFactorBudget factor ≤ (factorVariance factor : ℝ) := by
  have hv := Bool.and_eq_true_iff.mp (verifyPublishedSquaredReturnCalendar_all factor 0)
  have hr : 0 ≤ factorVariance factor ∧ factorProduct factor ≤ (factorVariance factor)^2 :=
    of_decide_eq_true hv.1
  fin_cases factor
  · exact le_rfl
  · exact expOU_checkedFactorBound (1/400) (by norm_num) (by norm_num) _ hr.1 hr.2
  · exact expOU_checkedFactorBound (1/4) (by norm_num) (by norm_num) _ hr.1 hr.2
  · exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩

/-- The published radius encloses any three block averages whose daily
prices obey the verified midpoint and radius inequalities. -/
theorem publishedSquaredReturnCalendar_sound (factor : Fin 4) (market : Fin 3)
    (price : Fin 3 → ℝ)
    (h :
      ∀ i, let b := (publishedSquaredReturnCalendar factor market i).daily
      (b.midpoint : ℝ) - (b.radiusUpper : ℝ) ≤ price i ∧
        price i ≤ (b.midpoint : ℝ) + (b.radiusUpper : ℝ)) :
    let b := publishedSquaredReturnCalendar factor market
    let r : ℝ := publishedSquaredReturnRadius factor market
    (squaredReturnCalendarMidpoint b : ℝ) - r ≤
      ∑ i, ((b i).fixings : ℝ) * price i ∧
      (∑ i, ((b i).fixings : ℝ) * price i) ≤ (squaredReturnCalendarMidpoint b : ℝ) + r :=
  verifySquaredReturnCalendar_sound _ 252 _
    (Bool.and_eq_true_iff.mp (verifyPublishedSquaredReturnCalendar_all factor market)).2 price h

end DufetelleMath.MathematicalFinance
