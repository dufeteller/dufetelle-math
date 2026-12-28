/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LinearContinuation
import Mathlib.Analysis.LocallyConvex.Separation

/-! Uniform inverse bounds under strong convergence of operators and transposes. -/

open Filter Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A common lower estimate passes to pointwise limits without any compactness. -/
theorem graphBound_of_strongLimit (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F)
    {C : ℝ} (hC : ∀ i x, ‖x‖ ≤ C * ‖A i x‖)
    (h : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (B x))) (x : E) :
    ‖x‖ ≤ C * ‖B x‖ :=
  le_of_tendsto_of_tendsto tendsto_const_nhds ((h x).norm.const_mul C)
    (Eventually.of_forall fun i => hC i x)

/-- A uniformly bounded family of vectors can be tested against a norm-convergent
sequence of linear forms, with vanishing error. -/
theorem tendsto_testError_of_uniform_bound (L : ℕ → E →L[ℝ] ℝ) (M : E →L[ℝ] ℝ)
    (h : Tendsto L atTop (𝓝 M)) (x : ℕ → E) {C : ℝ} (hC : ∀ i, ‖x i‖ ≤ C) :
    Tendsto (fun i => M (x i) - L i (x i)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ((M-L i).le_opNorm (x i)).trans
    (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))) ?_
  simpa only [sub_self,norm_zero,zero_mul] using
    ((tendsto_const_nhds (x := M)).sub h).norm.mul_const C

/-- Uniformly bounded inverses persist when each primal and dual vector has a strong
limit. The transpose condition prevents loss of surjectivity in infinite dimension. -/
theorem isInvertible_of_strongLimit_and_transpose [CompleteSpace E] [CompleteSpace F]
    (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i, Function.Surjective (A i))
    (hb : ∀ i x, ‖x‖ ≤ C * ‖A i x‖)
    (h : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (B x)))
    (ht : ∀ L : F →L[ℝ] ℝ, Tendsto (fun i => L.comp (A i)) atTop (𝓝 (L.comp B))) :
    B.IsInvertible ∧ ∀ x, ‖x‖ ≤ C * ‖B x‖ := by
  have bound := graphBound_of_strongLimit A B hb h
  have anti : AntilipschitzWith (⟨C,hC⟩ : ℝ≥0) B := B.antilipschitz_of_bound bound
  refine ⟨isInvertible_of_bijective B ⟨anti.injective, ?_⟩, bound⟩
  intro y
  by_contra hy
  have hc : Convex ℝ (range B) := B.range.convex
  obtain ⟨L, c, hl, hlt⟩ := geometric_hahn_banach_closed_point hc
    (anti.isClosed_range B.uniformContinuous) (show y ∉ range B from hy)
  choose x hx using fun i => hs i y
  have hn (i : ℕ) : ‖x i‖ ≤ C * ‖y‖ := (hb i (x i)).trans_eq (by rw [hx])
  have he := tendsto_testError_of_uniform_bound _ _ (ht L) x hn
  have lim : Tendsto (fun i => L (B (x i))) atTop (𝓝 (L y)) := by
    simpa only [ContinuousLinearMap.comp_apply,hx,sub_add_cancel,zero_add] using he.add_const (L y)
  exact hlt.not_ge (le_of_tendsto lim (Eventually.of_forall fun i =>
    (hl _ (mem_range_self (f := B) (x i))).le))

/-- Once a limit solution is known, the same bound gives strong convergence for
varying right-hand sides. -/
theorem tendsto_solutions_of_strongLimit (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F)
    {C : ℝ} (hb : ∀ i x, ‖x‖ ≤ C * ‖A i x‖)
    (h : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (B x)))
    (u : ℕ → E) (x : E) (hu : Tendsto (fun i => A i (u i)) atTop (𝓝 (B x))) :
    Tendsto u atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => hb i (u i-x)) ?_
  simp only [map_sub]
  simpa only [sub_self,norm_zero,mul_zero] using (hu.sub (h x)).norm.const_mul C

end DufetelleMath.Analysis
