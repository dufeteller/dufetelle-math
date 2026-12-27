/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeContinuousImageGraph
import Mathlib.Topology.ContinuousMap.Compact

/-! Transporting continuous pivots and Bochner energy fields together. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E E' V V' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- A commuting square for the spatial embedding transports the
continuous-time pivot and Bochner graph together. -/
noncomputable def timeContinuousImageGraphMap {T : ℝ} (hT : 0 ≤ T)
    (R : E →L[ℝ] V) (R' : E' →L[ℝ] V') (A : E →L[ℝ] E') (B : V →L[ℝ] V')
    (h : R'.comp A = B.comp R) :
    timeContinuousImageGraph hT R →L[ℝ] timeContinuousImageGraph hT R' := by
  let μ := volume.restrict (Ioc 0 T)
  let U := B.compLeftContinuous ℝ (Icc (0 : ℝ) T)
  let W := A.compLpL 2 μ
  refine ((U.prodMap W).comp (timeContinuousImageGraph hT R).subtypeL).codRestrict _ fun x => ?_
  apply (mem_timeContinuousImageGraph_iff hT R' (U x.val.1) (W x.val.2)).mpr
  filter_upwards [(mem_timeContinuousImageGraph_iff hT R x.val.1 x.val.2).mp x.property,
    A.coeFn_compLpL x.val.2] with t ht ht'
  change W x.val.2 t = _ at ht'
  change B (x.val.1 (clampTimeInterval hT t)) = R' (W x.val.2 t)
  rw [ht,ht']
  exact (DFunLike.congr_fun h (x.val.2 t)).symm

/-- The transported continuous coordinate is the pointwise image under
the map of pivots. -/
theorem timeContinuousImageGraphMap_pivot {T : ℝ} (hT : 0 ≤ T)
    (R : E →L[ℝ] V) (R' : E' →L[ℝ] V') (A : E →L[ℝ] E') (B : V →L[ℝ] V')
    (h : R'.comp A = B.comp R) (u : timeContinuousImageGraph hT R) (t : Icc (0 : ℝ) T) :
    (timeContinuousImageGraphMap hT R R' A B h u).val.1 t = B (u.val.1 t) := rfl

/-- The transported energy coordinate is the Bochner lift of the map
between spatial graphs. -/
theorem timeContinuousImageGraphMap_energy {T : ℝ} (hT : 0 ≤ T)
    (R : E →L[ℝ] V) (R' : E' →L[ℝ] V') (A : E →L[ℝ] E') (B : V →L[ℝ] V')
    (h : R'.comp A = B.comp R) (u : timeContinuousImageGraph hT R) :
    (timeContinuousImageGraphMap hT R R' A B h u).val.2 =
      A.compLpL 2 (volume.restrict (Ioc 0 T)) u.val.2 := rfl

end DufetelleMath.Analysis
