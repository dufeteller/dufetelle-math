/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AdjointTranslationGroup

/-! Identity of value and dual translations on a zero-trace time graph. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- The identity on both coordinates gives the identity graph map. -/
theorem zeroTraceTimeGraphMap_identity (J : X →L[ℝ] Y) (a : ℝ)
    (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (hJ : J.comp P = Q.comp J)
    (hP : P = ContinuousLinearMap.id ℝ X) (hQ : Q = ContinuousLinearMap.id ℝ Y)
    (g : zeroTraceTimeGraph (μ := μ) J a) : zeroTraceTimeGraphMap J J a P Q hJ g = g := by
  apply Subtype.ext
  change (P.compLpL 2 μ g.val.1,Q.compLpL 2 μ g.val.2) = g.val
  rw [hP,hQ,compLpL_id,compLpL_id]
  rfl

/-- Symmetry and nondegeneracy force the adjoint of the identity to be
the identity. -/
theorem adjoint_identity (J : X →L[ℝ] X →L[ℝ] ℝ) (hJ : Function.Injective J)
    (hSym : ∀ u v, J u v = J v u) (P Q : X →L[ℝ] X)
    (hP : P = ContinuousLinearMap.id ℝ X) (h : ∀ u v, J (P u) v = J u (Q v)) :
    Q = ContinuousLinearMap.id ℝ X := by
  ext v : 1
  apply hJ
  ext u : 1
  change J (Q v) u = J v u
  rw [hSym (Q v) u,← h u v,hP,ContinuousLinearMap.id_apply,hSym u v]

end DufetelleMath.Analysis
