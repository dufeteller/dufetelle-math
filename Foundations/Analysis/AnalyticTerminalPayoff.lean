/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidualRadii
import Foundations.Analysis.TaylorSegmentRemainder
import Foundations.Analysis.TerminalTraceTransposition

/-! Analyticity, transposition and Taylor price bounds for a terminal payoff. -/

open Set Filter
open scoped Topology

namespace DufetelleMath.Analysis

variable {D X Y V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The terminal payoff of an analytic solution branch is analytic, and
its differential is the adjoint applied to the direct source variation. -/
theorem analytic_terminalPayoff_and_fderiv_of_branch
    [CompleteSpace D] [CompleteSpace X] [CompleteSpace Y]
    {F : D × X → Y} {u : D → X} {e : D}
    (hu : AnalyticAt ℝ u e) (hF : AnalyticAt ℝ F (e,u e))
    (hsol : ∀ᶠ d in 𝓝 e, F (d,u d) = F (e,u e))
    (hJ : (fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inr ℝ D X).IsInvertible)
    (tr : X →L[ℝ] V) (Φ : V →L[ℝ] ℝ) (base : ℝ) :
    let J := fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inr ℝ D X
    let fe := -(fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inl ℝ D X)
    let price (z : D) := base + Φ (tr (u z))
    AnalyticAt ℝ price e ∧ ∀ v, fderiv ℝ price e v = terminalTraceTransposition J tr Φ (fe v) := by
  intro J fe price
  let P := Φ.comp tr
  have hP : AnalyticAt ℝ price e := analyticAt_const.add ((P.analyticAt (u e)).comp hu)
  have hp : fderiv ℝ price e = P.comp (fderiv ℝ u e) :=
    ((P.hasFDerivAt.comp e hu.differentiableAt.hasFDerivAt).const_add base).fderiv
  have hdu := (analyticAt_branch_of_eventually_residual_eq hu.continuousAt hF hsol hJ).2
  refine ⟨hP,fun v => ?_⟩
  rw [hp,hdu]
  change P (-(J.inverse ((fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inl ℝ D X) v))) =
    P (J.inverse (-((fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inl ℝ D X) v)))
  rw [map_neg J.inverse]

/-- The first and second terminal price remainders inherit the exact
Taylor factors and the product of the trace and payoff norms. -/
theorem terminalPayoff_taylor_segment_remainders [CompleteSpace X]
    {u : D → X} {s : Set D} (hs : IsOpen s) (hu : AnalyticOnNhd ℝ u s)
    (x v : D) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ s)
    {U₂ U₃ : ℝ} (h₂ : ∀ e ∈ s, ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂)
    (h₃ : ∀ e ∈ s, ‖iteratedFDeriv ℝ 3 u e‖ ≤ U₃)
    (tr : X →L[ℝ] V) (Φ : V →L[ℝ] ℝ) :
    let price (z : D) := Φ (tr (u z))
    ‖price (x+v) - price x - fderiv ℝ price x v‖ ≤ ‖Φ‖ * ‖tr‖ * (U₂ * ‖v‖^2 / 2) ∧
      ‖price (x+v) - price x - fderiv ℝ price x v -
          (1/2 : ℝ) • iteratedFDeriv ℝ 2 price x (fun _ => v)‖ ≤ ‖Φ‖ * ‖tr‖ * (U₃ * ‖v‖^3 / 6) := by
  intro price
  let P := Φ.comp tr
  have hx : x ∈ s := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hall := hu x hx
  have h₁ : fderiv ℝ price x v = P (fderiv ℝ u x v) := by
    change fderiv ℝ (P ∘ u) x v = _
    rw [(P.hasFDerivAt.comp x hall.differentiableAt.hasFDerivAt).fderiv]
    rfl
  have h₂P : iteratedFDeriv ℝ 2 price x (fun _ => v) = P (iteratedFDeriv ℝ 2 u x (fun _ => v)) := by
    change iteratedFDeriv ℝ 2 (P ∘ u) x (fun _ => v) = _
    rw [P.iteratedFDeriv_comp_left (hall.contDiffAt : ContDiffAt ℝ 2 u x) (le_rfl : (2 : WithTop ℕ∞) ≤ 2)]
    rfl
  obtain ⟨hR₂,hR₃⟩ := analyticOnNhd_taylor_segment_remainders hs hu x v hseg h₂ h₃
  have hnorm (w : X) : ‖P w‖ ≤ ‖Φ‖ * ‖tr‖ * ‖w‖ :=
    (P.le_opNorm w).trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg w))
  constructor
  · rw [h₁]
    change ‖P (u (x+v)) - P (u x) - P (fderiv ℝ u x v)‖ ≤ _
    rw [← map_sub, ← map_sub]
    exact (hnorm _).trans (mul_le_mul_of_nonneg_left hR₂ (by positivity))
  · rw [h₁,h₂P]
    change ‖P (u (x+v)) - P (u x) - P (fderiv ℝ u x v) -
      (1/2 : ℝ) • P (iteratedFDeriv ℝ 2 u x (fun _ => v))‖ ≤ _
    rw [← map_smul, ← map_sub, ← map_sub, ← map_sub]
    exact (hnorm _).trans (mul_le_mul_of_nonneg_left hR₃ (by positivity))

end DufetelleMath.Analysis
