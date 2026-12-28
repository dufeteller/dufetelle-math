/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothInvertibleEvolution
import Foundations.Analysis.EvolutionCommutingGraphMap

/-! Smoothness of transported zero-trace evolutions. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)

/-- If the translated form and source are smooth in the translation parameter,
the solution orbit is smooth in the full zero-trace graph. -/
theorem contDiffAt_transported_zeroTraceEvolution
    (J : X →L[ℝ] X →L[ℝ] ℝ)
    (A : P → ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ d, AEStronglyMeasurable (A d) τ)
    (C : P → ℝ≥0) (hC : ∀ d, ∀ᵐ t ∂τ, ‖A d t‖ ≤ C d)
    (S : P → X →L[ℝ] X) (Q : P → (X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (hJ : ∀ d, J.comp (S d) = (Q d).comp J)
    (g : zeroTraceTimeGraph (μ := τ) J 0) {n : WithTop ℕ∞} {d₀ : P}
    (he : ∀ᶠ d in 𝓝 d₀, ∀ᵐ t ∂τ, (A d t).comp (S d) = (Q d).comp (A d₀ t))
    (hInv : (zeroTraceEvolutionOperator J (A d₀) (hA d₀) (C d₀) (hC d₀)).IsInvertible)
    (hs : ContDiffAt ℝ n (fun d => zeroTraceEvolutionOperator J (A d) (hA d) (C d) (hC d)) d₀)
    (hData : let F := zeroTraceEvolutionOperator J (A d₀) (hA d₀) (C d₀) (hC d₀) g
      ContDiffAt ℝ n (fun d => (Q d).compLpL 2 τ F) d₀) :
    ContDiffAt ℝ n (fun d => zeroTraceTimeGraphMap (μ := τ) J J 0 (S d) (Q d) (hJ d) g) d₀ := by
  let _ : CompleteSpace (zeroTraceTimeGraph (μ := τ) J 0) := completeSpace_zeroTraceTimeGraph J 0
  let E (d : P) := zeroTraceEvolutionOperator J (A d) (hA d) (C d) (hC d)
  let F (d : P) := (Q d).compLpL 2 τ (E d₀ g)
  let u (d : P) := zeroTraceTimeGraphMap (μ := τ) J J 0 (S d) (Q d) (hJ d) g
  refine contDiffAt_solution_of_eventually_linear_eq E F u hs hData hInv ?_
  filter_upwards [he] with d hd
  exact zeroTraceEvolutionOperator_comp_graphMap (S d) (Q d) J J (hJ d) (A d) (A d₀)
    (hA d) (hA d₀) (C d) (C d₀) (hC d) (hC d₀) hd g

end DufetelleMath.Analysis
