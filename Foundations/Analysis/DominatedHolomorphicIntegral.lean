/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Holomorphy of a parameter-dependent Bochner integral under local domination. -/

open Filter MeasureTheory Metric Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- A common integrable envelope on a disk allows averaging complex
differentiable functions whose parameter slices are measurable. -/
theorem analyticOnNhd_integral_of_dominated_ball
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : ℂ} {R : ℝ} {F : ℂ → Ω → ℂ}
    (hMeas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hDiff : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (F · ω) (ball c R))
    {B : Ω → ℝ} (hB : Integrable B μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ z ∈ ball c R, ‖F z ω‖ ≤ B ω) :
    AnalyticOnNhd ℂ (fun z => ∫ ω, F z ω ∂μ) (ball c R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro t ht
  let r := (R-dist t c)/3
  have htR : dist t c < R := ht
  have hr : 0 < r := by dsimp only [r]; linarith
  have hInside (z : ℂ) (hz : z ∈ ball t r) : z ∈ ball c R := by
    have hz' : dist z t < r := hz
    change dist z c < R
    have hd := dist_triangle z t c
    dsimp only [r] at hz'
    linarith
  have hClosed (z : ℂ) (hz : z ∈ ball t r) : closedBall z r ⊆ ball c R := by
    intro w hw
    have hz' : dist z t < r := hz
    have hw' : dist w z ≤ r := hw
    have h₁ := dist_triangle w z t
    have h₂ := dist_triangle w t c
    change dist w c < R
    dsimp only [r] at hz' hw'
    linarith
  have htDiff : ∀ᵐ ω ∂μ, HasDerivAt (F · ω) (deriv (F · ω) t) t :=
    hDiff.mono fun ω hω => (hω.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have hMeasDerivative : AEStronglyMeasurable (fun ω => deriv (F · ω) t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t) (f := fun z ω => slope (F · ω) t z) ?_ ?_
    · intro z
      simp only [slope_def_field,div_eq_mul_inv]
      exact ((hMeas z).sub (hMeas t)).mul aestronglyMeasurable_const
    · exact htDiff.mono fun _ h => h.tendsto_slope
  have hInt : Integrable (F t) μ := hB.mono' (hMeas t) (hBound.mono fun _ h => h t ht)
  let C (ω : Ω) := B ω/r
  have hC : Integrable C μ := by simpa only [C,div_eq_mul_inv] using hB.mul_const r⁻¹
  have hLip : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (C ω)) (F · ω) (ball t r) := by
    filter_upwards [hDiff,hBound] with ω hwDiff hwBound
    refine (convex_ball t r).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => hwDiff.differentiableAt (isOpen_ball.mem_nhds (hInside z hz))) ?_
    intro z hz
    have hc : DiffContOnCl ℂ (F · ω) (ball z r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z hr.ne']
      exact hwDiff.mono (hClosed z hz)
    have hCircle (y : ℂ) (hy : y ∈ sphere z r) : ‖F y ω‖ ≤ B ω :=
      hwBound y (hClosed z hz (sphere_subset_closedBall hy))
    have hNorm := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hc hCircle
    change (‖deriv (F · ω) z‖₊ : ℝ) ≤ (Real.nnabs (C ω) : ℝ)
    exact hNorm.trans (le_abs_self (C ω))
  exact ((hasDerivAt_integral_of_dominated_loc_of_lip (ball_mem_nhds _ hr)
    (Eventually.of_forall hMeas) hInt hMeasDerivative hLip hC htDiff).2.differentiableAt).differentiableWithinAt

end DufetelleMath.Analysis
