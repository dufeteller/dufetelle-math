/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LocalDerivativeQuadraticRemainder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Quadratic and two-point bounds near an analytic reference state. -/

open Filter Metric Set
open scoped ContDiff Topology NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonlinear remainder has a two-point Lipschitz constant proportional
to the largest distance of either point from the reference state. -/
theorem exists_local_taylorRemainder_difference_le (f : E → F) (z : E)
    (hf : ContDiffAt ℝ 2 f z) :
    let R (x : E) := f x-f z-fderiv ℝ f z (x-z)
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ x ∈ ball z r, ∀ y ∈ ball z r,
      ‖R x-R y‖ ≤ K*max ‖x-z‖ ‖y-z‖*‖x-y‖ := by
  intro R
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  obtain ⟨K,U,hU,hL⟩ := hf'.exists_lipschitzOnWith
  have hD : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono (fun _ hx => hx.differentiableAt (by norm_num))
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (show {x | DifferentiableAt ℝ f x} ∈ 𝓝 z from hD))
  refine ⟨r,K,hr,K.coe_nonneg,?_⟩
  intro x hx y hy
  let ρ := max ‖x-z‖ ‖y-z‖
  let B := closedBall z ρ
  have hρ : ρ < r := max_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hx)
    (by simpa only [Metric.mem_ball,dist_eq_norm] using hy)
  have hBU : B ⊆ U ∩ {v | DifferentiableAt ℝ f v} :=
    (closedBall_subset_ball hρ).trans hB
  have hz : z ∈ U := mem_of_mem_nhds hU
  have hR (v : E) (hv : v ∈ B) :
      HasFDerivWithinAt R (fderiv ℝ f v-fderiv ℝ f z) B v := by
    have hDv := (hBU hv).2.hasFDerivAt
    have hz' := (fderiv ℝ f z).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const z)
    change HasFDerivWithinAt (fun x => f x-f z-fderiv ℝ f z (x-z)) _ B v
    exact ((hDv.sub_const (f z)).sub (by simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using hz')).hasFDerivWithinAt
  have hb (v : E) (hv : v ∈ B) : ‖fderiv ℝ f v-fderiv ℝ f z‖ ≤ (K : ℝ)*ρ := by
    have hd := hL.dist_le_mul v (hBU hv).1 z hz
    rw [dist_eq_norm,dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by simpa only [B,Metric.mem_closedBall,dist_eq_norm] using hv) K.coe_nonneg)
  have hx' : x ∈ B := Metric.mem_closedBall.mpr ((dist_eq_norm x z).trans_le (le_max_left _ _))
  have hy' : y ∈ B := Metric.mem_closedBall.mpr ((dist_eq_norm y z).trans_le (le_max_right _ _))
  exact (convex_closedBall z ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hR hb hy' hx'

/-- Analyticity gives the same local two-point quadratic estimate in real
Banach spaces. -/
theorem exists_analytic_taylorRemainder_difference_le [CompleteSpace F] (f : E → F) (z : E)
    (hf : AnalyticAt ℝ f z) :
    let R (x : E) := f x-f z-fderiv ℝ f z (x-z)
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ x ∈ ball z r, ∀ y ∈ ball z r,
      ‖R x-R y‖ ≤ K*max ‖x-z‖ ‖y-z‖*‖x-y‖ :=
  exists_local_taylorRemainder_difference_le f z hf.contDiffAt

end DufetelleMath.Analysis
