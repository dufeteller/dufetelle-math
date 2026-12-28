/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator

/-! Inverse coordinate transformations on Bochner graphs. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.Analysis

noncomputable section

private theorem compLpL_leftInverse {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (A B : E →L[ℝ] E) (h : ∀ v, A (B v) = v) (u : Lp E 2 μ) :
    A.compLpL 2 μ (B.compLpL 2 μ u) = u := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (p := 2) (B.compLpL 2 μ u), B.coeFn_compLpL (p := 2) u]
    with t ha hb
  rw [ha,hb,h]

/-- Opposite transformations of both coordinates give opposite
transformations of the Bochner graph, when they intertwine its inclusion. -/
theorem zeroTraceTimeGraphMap_leftInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (J : E →L[ℝ] F) (a : ℝ)
    (A B : E →L[ℝ] E) (P Q : F →L[ℝ] F)
    (hA : J.comp A = P.comp J) (hB : J.comp B = Q.comp J)
    (hAB : ∀ v, A (B v) = v) (hPQ : ∀ v, P (Q v) = v)
    (u : zeroTraceTimeGraph (μ := μ) J a) :
    zeroTraceTimeGraphMap J J a A P hA (zeroTraceTimeGraphMap J J a B Q hB u) = u := by
  apply Subtype.ext
  apply Prod.ext
  · exact compLpL_leftInverse A B hAB u.val.1
  · exact compLpL_leftInverse P Q hPQ u.val.2

end
end DufetelleMath.Analysis
