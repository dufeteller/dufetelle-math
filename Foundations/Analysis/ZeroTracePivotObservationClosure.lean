/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotTraceMap

/-! Passing a bounded observation of an energy state to its continuous pivot trace. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T

/-- A bounded observation that vanishes on the state at almost every
time also vanishes on the continuous pivot trace at every time. -/
theorem zeroTracePivotTrace_observation_eq_zero_of_ae (hT : 0 ≤ T) (S : V →L[ℝ] H) (M : H →L[ℝ] W)
    (g : zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0)
    (h : ∀ᵐ t ∂τ, M (S (g.val.1 t)) = 0) :
    ∀ t : Θ, M (zeroTracePivotTrace hT S g t) = 0 := by
  let r := zeroTracePivotTrace hT S g
  let R : C(Θ,W) := ⟨fun t => M (r t),M.continuous.comp r.continuous⟩
  let P := M.comp S
  obtain ⟨h₀,hR,_⟩ := zeroTracePivotTrace_spec hT S g
  have he := (mem_timeContinuousImageGraph_iff hT S r g.val.1).mp hR
  have ht : ∀ᵐ t ∂τ, R (clampTimeInterval hT t) = P (g.val.1 t) := he.mono fun _ ht => congrArg M ht
  have he₀ : R ⟨0,le_rfl,hT⟩ = 0 := (congrArg M h₀).trans (map_zero M)
  have hZ : ((0 : C(Θ,W)),g.val.1) ∈ timeContinuousImageGraph hT P := by
    apply (mem_timeContinuousImageGraph_iff hT P 0 g.val.1).mpr
    exact h.mono fun _ h => h.symm
  have hR' : (R,g.val.1) ∈ timeContinuousImageGraph hT P := (mem_timeContinuousImageGraph_iff hT P R g.val.1).mpr ht
  have heq : R = 0 := continuousPivotTrace_unique hT P g.val.1 R 0 he₀ rfl hR' hZ
  exact fun t => congrArg (fun q : C(Θ,W) => q t) heq

end DufetelleMath.Analysis
