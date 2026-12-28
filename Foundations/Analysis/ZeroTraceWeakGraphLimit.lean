/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePrimitiveLp
import Foundations.Analysis.GalerkinStrongConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Weak compactness retaining both coordinates of the zero-trace time graph. -/

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
  [SeparableSpace (Lp X 2 μ)] [SeparableSpace (Lp Y 2 μ)]

/-- A bounded sequence in the Hilbert-valued zero-trace graph has a
subsequence converging weakly in both Bochner coordinates to a graph element. -/
theorem exists_zeroTraceTimeGraph_subseq_weak_of_norm_le
    (J : X →L[ℝ] Y) (a : ℝ) (g : ℕ → zeroTraceTimeGraph (μ := μ) J a)
    {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C) :
    ∃ G : zeroTraceTimeGraph (μ := μ) J a, ‖G‖ ≤ C ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        (∀ L : Lp X 2 μ →L[ℝ] ℝ,
          Tendsto (fun n => L (g (k n)).val.1) atTop (𝓝 (L G.val.1))) ∧
        (∀ L : Lp Y 2 μ →L[ℝ] ℝ,
          Tendsto (fun n => L (g (k n)).val.2) atTop (𝓝 (L G.val.2))) := by
  let U (n : ℕ) := (g n).val.1
  let W (n : ℕ) := (g n).val.2
  have hU (n : ℕ) : ‖U n‖ ≤ C := (le_max_left _ _).trans (hC n)
  have hW (n : ℕ) : ‖W n‖ ≤ C := (le_max_right _ _).trans (hC n)
  obtain ⟨u,hu,k₁,hk₁,hlim₁⟩ := exists_subseq_weak_of_norm_le U hU
  obtain ⟨w,hw,k₂,hk₂,hlim₂⟩ := exists_subseq_weak_of_norm_le (W ∘ k₁) (fun n => hW (k₁ n))
  let k := k₁ ∘ k₂
  have hleft (L : Lp X 2 μ →L[ℝ] ℝ) :
      Tendsto (fun n => L (U (k n))) atTop (𝓝 (L u)) :=
    (hlim₁ L).comp hk₂.tendsto_atTop
  have hright (L : Lp Y 2 μ →L[ℝ] ℝ) :
      Tendsto (fun n => L (W (k n))) atTop (𝓝 (L w)) := hlim₂ L
  let A := J.compLpL 2 μ
  let B : Lp Y 2 μ →L[ℝ] Lp Y 2 μ := timePrimitiveLp a
  let r := A u-B w
  let L : Lp Y 2 μ →L[ℝ] ℝ := innerSL ℝ r
  have hlim : Tendsto (fun n => L (A (U (k n))-B (W (k n)))) atTop (𝓝 (L r)) := by
    simpa only [L, r, map_sub, ContinuousLinearMap.comp_apply] using
      (hleft (L.comp A)).sub (hright (L.comp B))
  have hz (n : ℕ) : A (U n)-B (W n) = 0 := (g n).prop
  have hzero : Tendsto (fun n => L (A (U (k n))-B (W (k n)))) atTop (𝓝 (0 : ℝ)) := by
    simp only [hz,map_zero]
    exact tendsto_const_nhds
  have hEq := tendsto_nhds_unique hlim hzero
  change ⟪r,r⟫_ℝ = 0 at hEq
  rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hEq
  have hg : (u,w) ∈ zeroTraceTimeGraph (μ := μ) J a := hEq
  exact ⟨⟨(u,w),hg⟩,max_le hu hw,k,hk₁.comp hk₂,hleft,hright⟩

end DufetelleMath.Analysis
