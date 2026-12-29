/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CompactPathInverse
import Foundations.Analysis.MovingObservationGraph
import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Transfer a compact-path equivalence and its inverse bound together. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ} (hT : 0 ≤ T)

local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "π₀" => projIcc 0 T hT
local notation "V'" => (V →L[ℝ] ℝ)

theorem hasBoundedOrbitInverse_of_compactPath (J : V →L[ℝ] V') (A : C(Θ,V →L[ℝ] V')) (K : ℝ)
    (h : ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp V' 2 τ,
      E.toContinuousLinearMap = zeroTraceEvolutionOfClass J (boundedBochnerTimePath hT A) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ K) :
    HasBoundedOrbitInverse hT J A K :=
  Exists.imp (fun E he => ⟨isOrbitEvolution_of_compactPath hT J A E he.1,he.2⟩) h

end DufetelleMath.Analysis
