/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRelativeFluxProfiles
import Foundations.Analysis.LocalQuadraticDifference
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Analytic CIR currents with a scalar multiplier algebra and a separate state space. -/

open Filter Metric Set
open scoped Ring Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {𝕜 A E X Y : Type*} [RCLike 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  [CompleteSpace A] [Nontrivial A] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Lift the scalar horizontal and covariance factors against the
constant state and the perturbation through separate bounded maps. -/
noncomputable def cirMixedRelativeFluxProfiles (L : A →L[𝕜] Y) (B : A →L[𝕜] X →L[𝕜] Y)
    (U : E →L[𝕜] X) (H P K : E →L[𝕜] A) (z : E) : Y × Y :=
  let v := cirRelativeFluxProfiles 0 H P K z
  (L v.1+B v.1 (U z),L v.2+B v.2 (U z))

omit [Nontrivial A] in
private theorem cirRelativeFluxProfiles_zero_at_zero (H P K : E →L[𝕜] A) :
    cirRelativeFluxProfiles 0 H P K 0 = (1,1) := by
  obtain ⟨hS,_⟩ := banachBinomialSeries_zero_and_hasFDerivAt 𝕜 A (1/2) (by norm_num)
  obtain ⟨hI,_⟩ := banachBinomialSeries_zero_and_hasFDerivAt 𝕜 A (-(1 : ℝ)/2) (by norm_num)
  have hS₀ : (sqrtOneAdd (𝕂 := 𝕜) (0 : A)) = 1 := hS
  have hI₀ : (invSqrtOneAdd (𝕂 := 𝕜) (0 : A)) = 1 := hI
  simp [cirRelativeFluxProfiles,normalizedPriceCoefficients,hS₀,hI₀]

/-- The state need not belong to the scalar algebra. A bounded mixed
product gives analytic currents with the full and half scalar variations. -/
theorem cirMixedRelativeFluxProfiles_analytic_and_deriv (L : A →L[𝕜] Y) (B : A →L[𝕜] X →L[𝕜] Y)
    (U : E →L[𝕜] X) (H P K : E →L[𝕜] A) :
    let S := H+P-K
    let V := (B 1).comp U
    AnalyticAt 𝕜 (cirMixedRelativeFluxProfiles L B U H P K) 0 ∧
      HasFDerivAt (cirMixedRelativeFluxProfiles L B U H P K)
        ((L.comp S+V).prod (L.comp ((1/2 : 𝕜) • S)+V)) 0 := by
  intro S V
  let f := cirRelativeFluxProfiles 0 H P K
  let f₁ (x : E) := (f x).1
  let f₂ (x : E) := (f x).2
  have h₀ : f 0 = (1,1) := cirRelativeFluxProfiles_zero_at_zero H P K
  have hf₁ : f₁ 0 = 1 := congrArg Prod.fst h₀
  have hf₂ : f₂ 0 = 1 := congrArg Prod.snd h₀
  have hfa : AnalyticAt 𝕜 f 0 := (cirRelativeFluxProfiles_analytic_and_deriv 0 H P K).1
  have hfd : HasFDerivAt f (S.prod ((1/2 : 𝕜) • S)) 0 := by
    simpa only [zero_add] using (cirRelativeFluxProfiles_analytic_and_deriv 0 H P K).2
  have hD₁ : HasFDerivAt f₁ S 0 := by
    have e : (ContinuousLinearMap.fst 𝕜 A A).comp (S.prod ((1/2 : 𝕜) • S)) = S := by ext x; rfl
    simpa only [e] using hfd.fst
  have hD₂ : HasFDerivAt f₂ ((1/2 : 𝕜) • S) 0 := by
    have e : (ContinuousLinearMap.snd 𝕜 A A).comp (S.prod ((1/2 : 𝕜) • S)) = (1/2 : 𝕜) • S := by ext x; rfl
    simpa only [e] using hfd.snd
  have hA (g : E → A) (hg : AnalyticAt 𝕜 g 0) :
      AnalyticAt 𝕜 (fun x => L (g x)+B (g x) (U x)) 0 := by
    have hpair : AnalyticAt 𝕜 (fun x => (g x,U x)) 0 := hg.prod (U.analyticAt 0)
    have hB : AnalyticAt 𝕜 (fun p : A × X => B p.1 p.2) ((fun x => (g x,U x)) (0 : E)) :=
      B.analyticAt_bilinear (g 0,U 0)
    have hL : AnalyticAt 𝕜 (fun x => L (g x)) 0 := (L.analyticAt (g 0)).comp hg
    have hMix := hB.comp (f := fun x => (g x,U x)) hpair
    exact hL.add hMix
  have hD (g : E → A) (g' : E →L[𝕜] A) (hDg : HasFDerivAt g g' 0) (hg : g 0 = 1) :
      HasFDerivAt (fun x => L (g x)+B (g x) (U x)) (L.comp g'+V) 0 := by
    have hL := L.hasFDerivAt.comp 0 hDg
    have hB := (B.hasFDerivAt.comp 0 hDg).clm_apply U.hasFDerivAt
    change HasFDerivAt ((fun x => L (g x)) + fun x => B (g x) (U x)) (L.comp g'+(B 1).comp U) 0
    simpa only [Function.comp_def,hg,U.map_zero,ContinuousLinearMap.flip_apply,ContinuousLinearMap.map_zero,
      ContinuousLinearMap.flip_zero,add_zero] using hL.add hB
  have hfa₁ : AnalyticAt 𝕜 f₁ 0 := ((ContinuousLinearMap.fst 𝕜 A A).analyticAt (f 0)).comp hfa
  have hfa₂ : AnalyticAt 𝕜 f₂ 0 := ((ContinuousLinearMap.snd 𝕜 A A).analyticAt (f 0)).comp hfa
  exact ⟨(hA f₁ hfa₁).prod (hA f₂ hfa₂),(hD f₁ S hD₁ hf₁).prodMk (hD f₂ _ hD₂ hf₂)⟩

section RealRemainder

variable {B₀ E₀ X₀ Y₀ : Type*} [NormedCommRing B₀] [NormedAlgebra ℝ B₀] [CompleteSpace B₀] [Nontrivial B₀]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]

/-- Subtracting the physical linearized currents gives a quadratic
remainder and its two-point small-ball Lipschitz estimate. -/
theorem cirMixedRelativeFluxProfiles_remainder_bounds (L : B₀ →L[ℝ] Y₀) (B : B₀ →L[ℝ] X₀ →L[ℝ] Y₀)
    (U : E₀ →L[ℝ] X₀) (H P K : E₀ →L[ℝ] B₀) :
    let S := H+P-K
    let V := (B 1).comp U
    let D := (L.comp S+V).prod (L.comp ((1/2 : ℝ) • S)+V)
    let f := cirMixedRelativeFluxProfiles L B U H P K
    let R (x : E₀) := f x-f 0-D x
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      (∀ x ∈ ball (0 : E₀) r, ‖R x‖ ≤ C*‖x‖^2) ∧
      ∀ x ∈ ball (0 : E₀) r, ∀ y ∈ ball (0 : E₀) r,
        ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
  intro S V D f R
  have hf := cirMixedRelativeFluxProfiles_analytic_and_deriv L B U H P K
  have hD : fderiv ℝ f 0 = D := hf.2.fderiv
  obtain ⟨r,C,hr,hC,h⟩ := exists_analytic_taylorRemainder_difference_le f 0 hf.1
  have hR : ∀ x ∈ ball (0 : E₀) r, ∀ y ∈ ball (0 : E₀) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by simpa only [R,hD,sub_zero] using h
  have hz : R 0 = 0 := by simp [R]
  refine ⟨r,C,hr,hC,?_,hR⟩
  intro x hx
  have Hx := hR x hx 0 (Metric.mem_ball_self hr)
  rw [hz,sub_zero,norm_zero,max_eq_left (norm_nonneg x),sub_zero] at Hx
  simpa only [mul_assoc,← pow_two] using Hx

end RealRemainder

end DufetelleMath.MathematicalFinance.BanachLSV
