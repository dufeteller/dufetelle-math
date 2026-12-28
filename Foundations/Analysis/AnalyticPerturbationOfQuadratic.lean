/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformQuadraticBranch
import Foundations.Analysis.IncompleteParameterBranch
import Foundations.Analysis.QuadraticSlice

/-! Continuation of a small quadratic solution under analytic perturbations. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E A X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Only the equation with parameters zero needs quantitative quadratic
estimates. The continuation parameter is allowed to be incomplete. -/
theorem exists_analyticPerturbationOfQuadratic
    (L : A →L[ℝ] X) (B : (A × X) →L[ℝ] (A × X) →L[ℝ] X)
    {K M r d : ℝ} (hL : ‖L‖ ≤ K) (hB : ‖B‖ ≤ M)
    (hr : 0 < r) (hMr : M*r ≤ 1/8) (hd : 0 < d) (hdr : d ≤ r) (hKd : K*d ≤ r/4)
    (f : X) (hf : ‖f‖ ≤ r/4) (F : E × X → X)
    (hs : ∀ x, F (0,x) = x - (f + B (0,x) (0,x)))
    (ha : ∀ x ∈ ball (0 : X) r, AnalyticAt ℝ F (0,x)) :
    ∃ u : E → X, AnalyticAt ℝ u 0 ∧
      (∀ᶠ e in 𝓝 (0 : E), u e ∈ ball (0 : X) r ∧ F (e,u e) = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : E),u 0), F p = 0 → p.2 = u p.1) ∧
      ∀ x ∈ closedBall (0 : X) r, F (0,x) = 0 → x = u 0 := by
  obtain ⟨v,_,hv⟩ := exists_analytic_uniform_quadratic_branch L B hL hB hr hMr hd hdr hKd f hf
  obtain ⟨hx,he,hu⟩ := hv 0 (mem_closedBall_self hd.le)
  rw [map_zero,add_zero] at he hu
  let x := v 0
  have hn : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have hb : ‖B‖ * ‖x‖ ≤ 1/8 :=
    (mul_le_mul hB hn (norm_nonneg _) ((norm_nonneg B).trans hB)).trans hMr
  have hpair : ‖((0 : A),x)‖ = ‖x‖ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg x)]
  have hs' : ‖B (0,x) (0,x)‖ ≤ 1/8*r := by
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [hpair]
    exact mul_le_mul hb hn (norm_nonneg _) (by norm_num)
  have hi : x ∈ ball (0 : X) r := by
    rw [mem_ball_zero_iff]
    calc
      ‖x‖ = ‖f + B (0,x) (0,x)‖ := congrArg norm he
      _ ≤ r/4 + 1/8*r := (norm_add_le _ _).trans (add_le_add hf hs')
      _ < r := by linarith
  have hz : F (0,x) = 0 := (hs x).trans (sub_eq_zero.mpr he)
  have hd' := quadraticSlice_bound B F f x hs (ha x hi).differentiableAt hb
  obtain ⟨u,hua,h₀,heq,he'⟩ := exists_analyticIncompleteBranch F x (ha x hi) hz hd'
  have ht : Tendsto u (𝓝 0) (𝓝 x) := h₀ ▸ hua.continuousAt.tendsto
  refine ⟨u,hua,(ht.eventually (isOpen_ball.mem_nhds hi)).and heq,?_,?_⟩
  · rw [h₀]; exact he'
  · intro y hy h
    rw [h₀]
    exact hu y hy (sub_eq_zero.mp ((hs y).symm.trans h))

end DufetelleMath.Analysis
