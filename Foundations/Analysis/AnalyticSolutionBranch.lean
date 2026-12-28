/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticFluxCombination

/-! Transport of a locally unique analytic branch along a bounded linear data map. -/

open Metric
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {W E X : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Analytic dependence on the data, with uniqueness on a closed state ball
and estimates of the Taylor remainder at zero. -/
def HasAnalyticSolutionBranch (R : W → X → Prop) (r d : ℝ) : Prop :=
  ∃ u : W → X, AnalyticOnNhd ℝ u (ball 0 d) ∧
    (∀ h ∈ closedBall (0 : W) d, u h ∈ closedBall (0 : X) r ∧ R h (u h) ∧
      ∀ x ∈ closedBall (0 : X) r, R h x → x = u h) ∧
    ∃ L : W →L[ℝ] X, HasFDerivAt u L 0 ∧
      let F (h : W) := u h - u 0 - L h
      ∃ s C : ℝ, 0 < s ∧ s ≤ d ∧ 0 ≤ C ∧
        (∀ h ∈ ball (0 : W) s, ‖F h‖ ≤ C*‖h‖^2) ∧
        ∀ h ∈ ball (0 : W) s, ∀ k ∈ ball (0 : W) s,
          ‖F h-F k‖ ≤ C*max ‖h‖ ‖k‖*‖h-k‖

theorem hasAnalyticSolutionBranch_comp (R : E → X → Prop) (M : W →L[ℝ] E)
    {r d δ K : ℝ} (hM : ‖M‖ ≤ K) (hδ : 0 < δ) (hd : K*δ < d)
    (hu : ∃ u : E → X, AnalyticOnNhd ℝ u (ball 0 d) ∧
      ∀ h ∈ closedBall (0 : E) d, u h ∈ closedBall (0 : X) r ∧ R h (u h) ∧
        ∀ x ∈ closedBall (0 : X) r, R h x → x = u h) :
    HasAnalyticSolutionBranch (fun w => R (M w)) r δ := by
  obtain ⟨u,ha,hs⟩ := hu
  have he (w : W) (hw : w ∈ closedBall (0 : W) δ) : M w ∈ ball (0 : E) d :=
    mem_ball_zero_iff.mpr ((M.le_opNorm w).trans_lt ((mul_le_mul hM (mem_closedBall_zero_iff.mp hw)
      (norm_nonneg w) ((norm_nonneg M).trans hM)).trans_lt hd))
  have hb : AnalyticOnNhd ℝ (u ∘ M) (ball 0 δ) :=
    fun w hw => (ha _ (he w (ball_subset_closedBall hw))).comp (M.analyticAt w)
  have hc := hb 0 (mem_ball_self hδ)
  have hf := hc.differentiableAt.hasFDerivAt
  obtain ⟨s,C,hs',hC,hq,hl⟩ := analyticRemainderBoundsAtZero hc hf
  refine ⟨u ∘ M,hb,fun w hw => hs _ (ball_subset_closedBall (he w hw)),
    _,hf,min s δ,C,lt_min hs' hδ,min_le_right _ _,hC,?_,?_⟩
  · exact fun w hw => hq w (ball_subset_ball (min_le_left _ _) hw)
  · exact fun w hw v hv => hl w (ball_subset_ball (min_le_left _ _) hw)
      v (ball_subset_ball (min_le_left _ _) hv)

end DufetelleMath.Analysis
