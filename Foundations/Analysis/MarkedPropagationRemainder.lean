/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticMarkedPropagation
import Foundations.Analysis.LocalQuadraticDifference

/-! Quadratic sensitivity of finitely many analytic propagations with fixed marks. -/

open Metric Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed finite list of marking operators requires no regularity of its
marks beyond bounded linearity. Analyticity of the interval maps at the
reference suffices for the terminal payoff. -/
theorem analyticAt_markedLinearPropagation
    (steps : List ((D → E →L[ℝ] E) × (E →L[ℝ] E))) (d₀ : D)
    (h : ∀ step ∈ steps, AnalyticAt ℝ step.1 d₀)
    {state : D → E} (hs : AnalyticAt ℝ state d₀) (payoff : E →L[ℝ] ℝ) :
    AnalyticAt ℝ (fun d => payoff (markedLinearPropagation steps d (state d))) d₀ := by
  induction steps generalizing state with
  | nil => exact (payoff.analyticAt _).comp hs
  | cons step steps ih =>
    have hp : AnalyticAt ℝ (fun d => step.2 (step.1 d (state d))) d₀ :=
      (step.2.analyticAt _).comp
        (((ContinuousLinearMap.apply ℝ E).analyticAt_bilinear (state d₀,step.1 d₀)).comp₂
          hs (h step (List.mem_cons_self ..)))
    exact ih (fun s hm => h s (List.mem_cons_of_mem _ hm)) hp

/-- Once the interval propagators on the physical pivot are analytic, any
finite marked payoff has a continuous differential and a quadratic remainder. -/
theorem exists_markedLinearPropagation_quadratic_remainder
    (steps : List ((D → E →L[ℝ] E) × (E →L[ℝ] E))) (d₀ : D)
    (h : ∀ step ∈ steps, AnalyticAt ℝ step.1 d₀)
    {state : D → E} (hs : AnalyticAt ℝ state d₀) (payoff : E →L[ℝ] ℝ) :
    let P (d : D) := payoff (markedLinearPropagation steps d (state d))
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ d ∈ ball d₀ r, |P d-P d₀-fderiv ℝ P d₀ (d-d₀)| ≤ C*‖d-d₀‖^2 := by
  intro P
  have hP : AnalyticAt ℝ P d₀ := analyticAt_markedLinearPropagation steps d₀ h hs payoff
  obtain ⟨r,C,hr,hC,hb⟩ := exists_analytic_taylorRemainder_difference_le P d₀ hP
  refine ⟨r,C,hr,hC,fun d hd => ?_⟩
  have he := hb d hd d₀ (mem_ball_self hr)
  simpa only [Real.norm_eq_abs,sub_self,map_zero,sub_zero,norm_zero,max_eq_left (norm_nonneg (d-d₀)),mul_assoc,← pow_two] using he

end DufetelleMath.Analysis
