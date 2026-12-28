/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedSectionSplit
import Foundations.Analysis.TimePrimitiveLp
import Foundations.Analysis.BochnerOperatorComposition

/-! A bounded section of the spatial and dual maps splits the zero-trace time graph. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X Y X₀ Y₀ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- Commuting bounded sections in state and dual variables give a bounded
section after imposing the zero-trace weak time primitive. -/
theorem zeroTraceTimeGraphMap_section (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀) (a : ℝ)
    (p : X →L[ℝ] X₀) (l : X₀ →L[ℝ] X) (r : Y →L[ℝ] Y₀) (s : Y₀ →L[ℝ] Y)
    (hp : J₀.comp p = r.comp J) (hl : J.comp l = s.comp J₀)
    (hpl : p.comp l = ContinuousLinearMap.id ℝ X₀)
    (hrs : r.comp s = ContinuousLinearMap.id ℝ Y₀) :
    (zeroTraceTimeGraphMap (μ := μ) J J₀ a p r hp).comp (zeroTraceTimeGraphMap J₀ J a l s hl) =
      ContinuousLinearMap.id ℝ (zeroTraceTimeGraph (μ := μ) J₀ a) := by
  ext g : 1
  apply Subtype.ext
  change (p.compLpL 2 μ (l.compLpL 2 μ g.val.1),r.compLpL 2 μ (s.compLpL 2 μ g.val.2)) = g.val
  have h₁ := DFunLike.congr_fun (compLpL_comp μ 2 p l) g.val.1
  have h₂ := DFunLike.congr_fun (compLpL_comp μ 2 r s) g.val.2
  rw [hpl,compLpL_id] at h₁
  rw [hrs,compLpL_id] at h₂
  apply Prod.ext
  · exact h₁.symm
  · exact h₂.symm

/-- The weak evolution graph splits into its projected time graph and the
kernel of that projection. Both coordinates have the same zero trace. -/
noncomputable def zeroTraceTimeGraph_boundedSectionSplit (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀) (a : ℝ)
    (p : X →L[ℝ] X₀) (l : X₀ →L[ℝ] X) (r : Y →L[ℝ] Y₀) (s : Y₀ →L[ℝ] Y)
    (hp : J₀.comp p = r.comp J) (hl : J.comp l = s.comp J₀)
    (hpl : p.comp l = ContinuousLinearMap.id ℝ X₀)
    (hrs : r.comp s = ContinuousLinearMap.id ℝ Y₀) :
    zeroTraceTimeGraph (μ := μ) J a ≃L[ℝ]
      zeroTraceTimeGraph (μ := μ) J₀ a × (zeroTraceTimeGraphMap (μ := μ) J J₀ a p r hp).ker :=
  boundedSectionSplit (zeroTraceTimeGraphMap J J₀ a p r hp) (zeroTraceTimeGraphMap J₀ J a l s hl)
    (zeroTraceTimeGraphMap_section J J₀ a p l r s hp hl hpl hrs)

end DufetelleMath.Analysis
