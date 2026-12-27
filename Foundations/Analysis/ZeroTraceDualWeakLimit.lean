/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceWeakGraphLimit

/-! Weak zero-trace graph limits with Hilbert dual derivative coordinates. -/

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

universe u

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] [SeparableSpace (Lp X 2 μ)]

local notation "D" => (X →L[ℝ] ℝ)

/-- With its derivative in the Hilbert dual, every bounded zero-trace
sequence has a graph limit weakly in both Bochner coordinates. -/
theorem exists_zeroTraceTimeGraph_dual_subseq_weak_of_norm_le
    (J : X →L[ℝ] D) (a : ℝ) (g : ℕ → zeroTraceTimeGraph (μ := μ) J a)
    {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C) :
    ∃ G : zeroTraceTimeGraph (μ := μ) J a, ‖G‖ ≤ C ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        (∀ L : (Lp X 2 μ) →L[ℝ] ℝ, Tendsto (fun n => L (g (k n)).val.1) atTop (𝓝 (L G.val.1))) ∧
        (∀ L : (Lp D 2 μ) →L[ℝ] ℝ, Tendsto (fun n => L (g (k n)).val.2) atTop (𝓝 (L G.val.2))) := by
  let S : X ≃ₗᵢ[ℝ] D := toDual ℝ X
  let R : D →L[ℝ] X := S.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P : X →L[ℝ] D := S.toContinuousLinearEquiv.toContinuousLinearMap
  let J' := R.comp J
  let I := ContinuousLinearMap.id ℝ X
  have hR : J'.comp I = R.comp J := by ext x; rfl
  have hP : J.comp I = P.comp J' := by
    apply ContinuousLinearMap.ext
    intro x
    exact (S.apply_symm_apply (J x)).symm
  let G₀ := zeroTraceTimeGraphMap (μ := μ) J J' a I R hR
  let G₁ := zeroTraceTimeGraphMap (μ := μ) J' J a I P hP
  have hB (u : (Lp D 2 μ)) : ‖R.compLpL 2 μ u‖ ≤ ‖u‖ := by
    have hn : ‖R.compLpL 2 μ u‖ ≤ 1*‖u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [R.coeFn_compLpL u] with t ht
      rw [ht,one_mul]
      change ‖S.symm (u t)‖ ≤ _
      rw [S.symm.norm_map]
    simpa only [one_mul] using hn
  have hA (u : (Lp X 2 μ)) : ‖P.compLpL 2 μ u‖ ≤ ‖u‖ := by
    have hn : ‖P.compLpL 2 μ u‖ ≤ 1*‖u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [P.coeFn_compLpL u] with t ht
      rw [ht,one_mul]
      change ‖S (u t)‖ ≤ _
      rw [S.norm_map]
    simpa only [one_mul] using hn
  have hId (u : (Lp X 2 μ)) : I.compLpL 2 μ u = u := by
    apply Lp.ext
    exact I.coeFn_compLpL u
  have hPR (u : (Lp D 2 μ)) : P.compLpL 2 μ (R.compLpL 2 μ u) = u := by
    apply Lp.ext
    filter_upwards [P.coeFn_compLpL (R.compLpL 2 μ u),R.coeFn_compLpL u] with t ht ht'
    rw [ht,ht']
    exact S.apply_symm_apply (u t)
  have hG₀ (u : zeroTraceTimeGraph (μ := μ) J a) : (G₀ u).val = (u.val.1,R.compLpL 2 μ u.val.2) := by
    rw [show (G₀ u).val = (I.compLpL 2 μ u.val.1,R.compLpL 2 μ u.val.2) from rfl,hId]
  have hG₁ (u : zeroTraceTimeGraph (μ := μ) J' a) : (G₁ u).val = (u.val.1,P.compLpL 2 μ u.val.2) := by
    rw [show (G₁ u).val = (I.compLpL 2 μ u.val.1,P.compLpL 2 μ u.val.2) from rfl,hId]
  have hg₀ (n : ℕ) : ‖G₀ (g n)‖ ≤ C := by
    change ‖(G₀ (g n)).val‖ ≤ _
    rw [hG₀]
    exact (max_le_max le_rfl (hB _)).trans (hC n)
  obtain ⟨G,hG,k,hk,hleft,hright⟩ :=
    exists_zeroTraceTimeGraph_subseq_weak_of_norm_le J' a (G₀ ∘ g) hg₀
  have hg₁ : ‖G₁ G‖ ≤ C := by
    change ‖(G₁ G).val‖ ≤ _
    rw [hG₁]
    exact (max_le_max le_rfl (hA _)).trans hG
  refine ⟨G₁ G,hg₁,k,hk,?_,?_⟩
  · intro L
    simpa only [Function.comp_apply,hG₀,hG₁] using hleft L
  · intro L
    simpa only [Function.comp_apply,hG₀,hG₁,ContinuousLinearMap.comp_apply,hPR] using
      hright (L.comp (P.compLpL 2 μ))

end DufetelleMath.Analysis
