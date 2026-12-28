/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticFluxCombination

/-! Synchronizing local observations with the Taylor estimates for one analytic map. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On one ball the same realization satisfies its observation relation,
is analytic, and has both quadratic and Lipschitz remainder bounds. -/
def IsAnalyticRealization (P : E → X → Prop) (u : E → X) : Prop :=
  ∃ (L : E →L[ℝ] X) (s C : ℝ), 0 < s ∧ 0 ≤ C ∧ HasFDerivAt u L 0 ∧
    AnalyticOnNhd ℝ u (closedBall 0 s) ∧ (∀ e ∈ closedBall (0 : E) s, P e (u e)) ∧
    let F (e : E) := u e - u 0 - L e
    (∀ e ∈ closedBall (0 : E) s, ‖F e‖ ≤ C*‖e‖^2) ∧
    ∀ e ∈ closedBall (0 : E) s, ∀ k ∈ closedBall (0 : E) s,
      ‖F e-F k‖ ≤ C*max ‖e‖ ‖k‖*‖e-k‖

variable [CompleteSpace X]

theorem isAnalyticRealization_iff {P : E → X → Prop} {u : E → X} :
    IsAnalyticRealization P u ↔ AnalyticAt ℝ u 0 ∧ ∀ᶠ e in 𝓝 (0 : E), P e (u e) := by
  constructor
  · rintro ⟨L,s,C,hs,_,_,ha,hp,_⟩
    exact ⟨ha _ (mem_closedBall_self hs.le), (eventually_mem_set.mpr
      (closedBall_mem_nhds (0 : E) hs)).mono hp⟩
  · rintro ⟨ha,hp⟩
    have d := ha.differentiableAt.hasFDerivAt
    obtain ⟨r,C,hr,hC,hq,hl⟩ := analyticRemainderBoundsAtZero ha d
    obtain ⟨s,hs,h⟩ := nhds_basis_closedBall.mem_iff.mp
      ((ha.eventually_analyticAt.and hp).and (eventually_mem_set.mpr (ball_mem_nhds 0 hr)))
    exact ⟨_,s,C,hs,hC,d,fun _ he => (h he).1.1,fun _ he => (h he).1.2,
      fun e he => hq e (h he).2,fun e he k hk => hl e (h he).2 k (h hk).2⟩

theorem IsAnalyticRealization.mono {P Q : E → X → Prop} {u : E → X}
    (hu : IsAnalyticRealization P u) (h : ∀ᶠ e in 𝓝 (0 : E), ∀ x, P e x → Q e x) :
    IsAnalyticRealization Q u := by
  obtain ⟨ha,hp⟩ := isAnalyticRealization_iff.mp hu
  exact isAnalyticRealization_iff.mpr ⟨ha,(h.and hp).mono fun _ he => he.1 _ he.2⟩

end DufetelleMath.Analysis
