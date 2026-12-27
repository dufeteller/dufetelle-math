/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceDualWeakLimit

/-! Weak derivative extraction retaining a zero-trace time derivative. -/

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace DufetelleMath.Analysis

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] [SeparableSpace (Lp X 2 μ)]

/-- Scalar test limits of bounded zero-trace graph approximations are
realized by a value field whose time derivative and initial trace remain in the graph. -/
theorem exists_zeroTraceTimeGraph_weakLimit_with_value_tests
    (J : X →L[ℝ] X →L[ℝ] ℝ) (a : ℝ)
    (g : ℕ → zeroTraceTimeGraph (μ := μ) J a) {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C)
    (f : ι → X →L[ℝ] ℝ) (y : ι → Lp ℝ 2 μ)
    (h : ∀ i, Tendsto (fun n => (f i).compLpL 2 μ (g n).val.1) atTop (𝓝 (y i))) :
    ∃ G : zeroTraceTimeGraph (μ := μ) J a, ‖G‖ ≤ C ∧
      ∀ i, (f i).compLpL 2 μ G.val.1 = y i := by
  obtain ⟨G,hG,k,hk,hWeak,-⟩ := exists_zeroTraceTimeGraph_dual_subseq_weak_of_norm_le J a g hC
  refine ⟨G,hG,?_⟩
  intro i
  let P := (f i).compLpL 2 μ
  let R : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (P G.val.1-y i)
  have hStrong : Tendsto (fun n => R (P (g (k n)).val.1)) atTop (𝓝 (R (y i))) :=
    R.continuous.continuousAt.tendsto.comp ((h i).comp hk.tendsto_atTop)
  have he : R (P G.val.1) = R (y i) := tendsto_nhds_unique (hWeak (R.comp P)) hStrong
  have hz : R (P G.val.1-y i) = 0 := by rw [map_sub,he,sub_self]
  change ⟪P G.val.1-y i,P G.val.1-y i⟫_ℝ = 0 at hz
  rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hz
  exact sub_eq_zero.mp hz

end DufetelleMath.Analysis
