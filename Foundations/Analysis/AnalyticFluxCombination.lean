/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LocalQuadraticDifference
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.Completion

/-! First variation and local remainder of linear and bilinear flux terms. -/

open Metric

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E W X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Passing to the isometric completion gives the analytic remainder estimates
also when the target is equipped only with its original normed space structure. -/
theorem analyticRemainderBoundsAtZero {g : E → Y} {D : E →L[ℝ] Y}
    (hg : AnalyticAt ℝ g 0) (hD : HasFDerivAt g D 0) :
    let R (x : E) := g x - g 0 - D x
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      (∀ x ∈ ball (0 : E) r, ‖R x‖ ≤ C*‖x‖^2) ∧
      ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
        ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
  intro R
  let I : Y →L[ℝ] UniformSpace.Completion Y := UniformSpace.Completion.toComplL
  have hi (y : Y) : ‖I y‖ = ‖y‖ := UniformSpace.Completion.norm_coe y
  have ha := (I.analyticAt (g 0)).comp hg
  have hd := I.hasFDerivAt.comp 0 hD
  obtain ⟨r,C,hr,hC,h⟩ := exists_analytic_taylorRemainder_difference_le (I ∘ g) 0 ha
  have hR : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
    simpa only [R,hd.fderiv,sub_zero,Function.comp_apply,ContinuousLinearMap.comp_apply,
      ← map_sub,hi] using h
  refine ⟨r,C,hr,hC,?_,hR⟩
  intro x hx
  have h₀ : R 0 = 0 := by simp [R]
  have h₁ := hR x hx 0 (mem_ball_self hr)
  rw [h₀,sub_zero,norm_zero,max_eq_left (norm_nonneg x),sub_zero] at h₁
  simpa only [mul_assoc,← pow_two] using h₁

/-- Combine an analytic profile with a linear source and a bilinear source
whose state input vanishes at the reference. Both remainder estimates hold
on the same ball in the full parameter space. -/
theorem analyticFluxCombination {f : E → W} {d : E →L[ℝ] W}
    (S : W →L[ℝ] Y) (B : W →L[ℝ] X →L[ℝ] Y) (P : E →L[ℝ] X)
    (hf : AnalyticAt ℝ f 0) (hd : HasFDerivAt f d 0) :
    let g (x : E) := S (f x) + B (f x) (P x)
    let D := S.comp d + (B (f 0)).comp P
    let R (x : E) := g x - g 0 - D x
    AnalyticAt ℝ g 0 ∧ HasFDerivAt g D 0 ∧
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      (∀ x ∈ ball (0 : E) r, ‖R x‖ ≤ C*‖x‖^2) ∧
      ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
        ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
  intro g D R
  have hg : AnalyticAt ℝ g 0 :=
    ((S.analyticAt (f 0)).comp hf).add ((B.analyticAt_bilinear (f 0,P 0)).comp₂ hf (P.analyticAt 0))
  have hD : HasFDerivAt g D 0 := by
    have hB := (B.hasFDerivAt.comp 0 hd).clm_apply P.hasFDerivAt
    change HasFDerivAt ((fun x => S (f x)) + fun x => B (f x) (P x))
      (S.comp d + (B (f 0)).comp P) 0
    simpa only [Function.comp_def,P.map_zero,ContinuousLinearMap.map_zero,add_zero] using
      (S.hasFDerivAt.comp 0 hd).add hB
  exact ⟨hg,hD,analyticRemainderBoundsAtZero hg hD⟩

end DufetelleMath.Analysis
