/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticRealization

/-! Projections of the two observations accompanying an analytic state. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {D X Z : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A bound on the two observations in the realized equations holds on
the same neighborhood on which both projections are analytic. -/
theorem IsAnalyticRealization.projectedPair {P : D → X × Z × Z → Prop}
    {f : D → X × Z × Z} (h : IsAnalyticRealization P f)
    {r : ℝ} (hb : ∀ y x, P y x → max ‖x.2.1‖ ‖x.2.2‖ ≤ r) :
    ∀ᶠ y in 𝓝 0, AnalyticAt ℝ (fun z => (f z).2.1) y ∧
      AnalyticAt ℝ (fun z => (f z).2.2) y ∧ max ‖(f y).2.1‖ ‖(f y).2.2‖ ≤ r := by
  obtain ⟨_,s,_,hs,_,_,ha,hp,_⟩ := h
  let u := ContinuousLinearMap.snd ℝ X (Z × Z)
  let w := (ContinuousLinearMap.fst ℝ Z Z).comp u
  let p := (ContinuousLinearMap.snd ℝ Z Z).comp u
  refine (eventually_mem_set.mpr (closedBall_mem_nhds (0 : D) hs)).mono fun y hy => ?_
  exact ⟨(w.analyticAt (f y)).comp (ha y hy),(p.analyticAt (f y)).comp (ha y hy),
    hb y (f y) (hp y hy)⟩

end DufetelleMath.Analysis
