/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.StrikeGridRowApproximation
import DufetelleMath.MathematicalFinance.FiniteStrikeGridWitness

/-! Measurable rounding cells produce exactly the weighted quote matrix of a finite grid. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The rounded score has a finite integral over its measurable cells.
Each grid weight is the integral of the original weight over the cell. -/
theorem integral_roundedStrikeRow_eq_sum {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype K] {μ : Measure ℝ}
    (w : ℝ → ℝ) (hw : Integrable w μ) (select : ℝ → K) (u : K → E)
    (hCells : ∀ j, MeasurableSet {k | select k = j}) :
    ∫ k, w k • u (select k) ∂μ = ∑ j : K, (∫ k in {k | select k = j}, w k ∂μ) • u j := by
  classical
  let wj (j : K) := ({k | select k = j} : Set ℝ).indicator w
  let term (j : K) (k : ℝ) := wj j k • u j
  have hwj (j : K) : Integrable (wj j) μ := hw.indicator (hCells j)
  have hi (j : K) : Integrable (term j) μ := (hwj j).smul_const (u j)
  have he (k : ℝ) : w k • u (select k) = ∑ j : K, term j k := by
    symm
    refine Finset.sum_eq_single (select k) (fun b hb hn => ?_) (fun hn => (hn (Finset.mem_univ _)).elim) |>.trans ?_
    · have hnot : k ∉ {k' | select k' = b} := Ne.symm hn
      simp only [term,wj,indicator_of_notMem hnot,zero_smul]
    · simp [term,wj,indicator_of_mem]
  calc
    _ = ∫ k, ∑ j : K, term j k ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = ∑ j : K, ∫ k, term j k ∂μ := integral_finsetSum _ (fun j _ => hi j)
    _ = _ := Finset.sum_congr rfl fun j _ => by
      change (∫ k, wj j k • u j ∂μ) = _
      rw [integral_smul_const,integral_indicator (hCells j)]

end DufetelleMath.MathematicalFinance
