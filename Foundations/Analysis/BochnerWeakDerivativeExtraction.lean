/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerPointwiseOperatorLimit
import Foundations.Analysis.GalerkinStrongConvergence

/-! Weak derivative extraction in Bochner L² from strong limits of test pairings. -/

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.Analysis

private theorem scalar_compLpL_comp_apply {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (u : Lp V 2 μ) :
    (P.comp Q).compLpL 2 μ u = P.compLpL 2 μ (Q.compLpL 2 μ u) := by
  apply Lp.ext
  filter_upwards [(P.comp Q).coeFn_compLpL u,P.coeFn_compLpL (Q.compLpL 2 μ u),Q.coeFn_compLpL u]
    with t h₀ h₁ h₂
  rw [h₀,h₁,h₂]
  rfl

/-- Bounded Bochner images have a weak limit with the prescribed test
coordinates if each of those scalar coordinates converges pointwise as an
operator on the spatial state space. -/
theorem exists_bochnerWeakLimit_with_test_coordinates {X V ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace (Lp V 2 μ)]
    (Q : ℕ → V →L[ℝ] V) (u : Lp V 2 μ) {C : ℝ} (hQ : ∀ n, ‖(Q n).compLpL 2 μ u‖ ≤ C)
    (f g : ι → V →L[ℝ] ℝ)
    (h : ∀ i x, Tendsto (fun n => f i (Q n x)) atTop (𝓝 (g i x))) :
    ∃ v : Lp V 2 μ, ‖v‖ ≤ C ∧ ∀ i, (f i).compLpL 2 μ v = (g i).compLpL 2 μ u := by
  let U (n : ℕ) := (Q n).compLpL 2 μ u
  obtain ⟨v,hv,k,hk,hWeak⟩ := exists_subseq_weak_of_norm_le U hQ
  refine ⟨v,hv,?_⟩
  intro i
  let P := (f i).compLpL 2 μ
  let y := (g i).compLpL 2 μ u
  have hP : Tendsto (P ∘ U) atTop (𝓝 y) := by
    refine (tendsto_compLpL_of_pointwise_scalar (fun n => (f i).comp (Q n)) (g i) u (h i)).congr fun n => ?_
    exact scalar_compLpL_comp_apply (f i) (Q n) u
  change P v = y
  let M : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (P v-y)
  have hStrong : Tendsto (fun n => M (P (U (k n)))) atTop (𝓝 (M y)) :=
    M.continuous.continuousAt.tendsto.comp (hP.comp hk.tendsto_atTop)
  have hEqual : M (P v) = M y := tendsto_nhds_unique (hWeak (M.comp P)) hStrong
  have hZero : M (P v-y) = 0 := by rw [map_sub,hEqual,sub_self]
  change ⟪P v-y,P v-y⟫_ℝ = 0 at hZero
  rw [real_inner_self_eq_norm_sq] at hZero
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hZero))

end DufetelleMath.Analysis
