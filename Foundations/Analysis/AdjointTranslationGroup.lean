/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerOperatorComposition
import Foundations.Analysis.TimePrimitiveLp

/-! Translation group laws for a paired value and dual evolution graph. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The nondegenerate symmetric pairing determines the reverse composition
law of the adjoint maps. -/
theorem adjointTranslation_reverse_add (J : X →L[ℝ] X →L[ℝ] ℝ)
    (hJ : Function.Injective J) (hSym : ∀ u v, J u v = J v u)
    (P Q : ℝ → X →L[ℝ] X) (hP : ∀ d e, P (d+e) = (P d).comp (P e))
    (hQ : ∀ d u v, J (P d u) v = J u (Q d v)) (d e : ℝ) :
    Q (d+e) = (Q e).comp (Q d) := by
  ext v : 1
  apply hJ
  ext u : 1
  change J (Q (d+e) v) u = J (Q e (Q d v)) u
  calc
    _ = J u (Q (d+e) v) := hSym _ _
    _ = J (P (d+e) u) v := (hQ _ _ _).symm
    _ = J (P d (P e u)) v := by rw [hP d e,ContinuousLinearMap.comp_apply]
    _ = J (P e u) (Q d v) := hQ _ _ _
    _ = J u (Q e (Q d v)) := hQ _ _ _
    _ = _ := hSym _ _

/-- Dual precomposition by the adjoint is a translation group. -/
theorem dualTranslation_add (Q : ℝ → X →L[ℝ] X)
    (hQ : ∀ d e, Q (d+e) = (Q e).comp (Q d)) (d e : ℝ) :
    (ContinuousLinearMap.compL ℝ X X ℝ).flip (Q (d+e)) =
      ((ContinuousLinearMap.compL ℝ X X ℝ).flip (Q d)).comp
        ((ContinuousLinearMap.compL ℝ X X ℝ).flip (Q e)) := by
  ext f x : 2
  change f (Q (d+e) x) = f (Q e (Q d x))
  rw [hQ d e,ContinuousLinearMap.comp_apply]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- Commuting translation groups on the values and the duals induce the
same group law on the whole zero-trace time graph. -/
theorem zeroTraceTimeGraphMap_add (J : X →L[ℝ] Y) (a : ℝ)
    (P : ℝ → X →L[ℝ] X) (Q : ℝ → Y →L[ℝ] Y)
    (h : ∀ d, J.comp (P d) = (Q d).comp J)
    (hP : ∀ d e, P (d+e) = (P d).comp (P e)) (hQ : ∀ d e, Q (d+e) = (Q d).comp (Q e)) (d e : ℝ) :
    zeroTraceTimeGraphMap (μ := μ) J J a (P (d+e)) (Q (d+e)) (h (d+e)) =
      (zeroTraceTimeGraphMap (μ := μ) J J a (P d) (Q d) (h d)).comp
        (zeroTraceTimeGraphMap (μ := μ) J J a (P e) (Q e) (h e)) := by
  ext g : 1
  apply Subtype.ext
  change ((P (d+e)).compLpL 2 μ g.val.1,(Q (d+e)).compLpL 2 μ g.val.2) =
    ((P d).compLpL 2 μ ((P e).compLpL 2 μ g.val.1),
      (Q d).compLpL 2 μ ((Q e).compLpL 2 μ g.val.2))
  rw [hP d e,hQ d e,compLpL_comp,compLpL_comp]
  rfl

end DufetelleMath.Analysis
