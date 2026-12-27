/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotPrimitiveUniformBound
import Foundations.Analysis.TimeContinuousImageGraph

/-! Continuous pivot traces obtained as limits of regularized primitives. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

/-- Strong Bochner convergence of the state and dual derivative of
regularized primitives gives a continuous pivot representative with
zero initial trace. -/
theorem exists_continuousPivotTrace_of_primitives {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H) (v : ℕ → ℝ → V)
    (iv : ∀ n, IntervalIntegrable (v n) volume 0 T)
    (U : ℕ → Lp V 2 (volume.restrict (Ioc 0 T)))
    (W : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (u : Lp V 2 (volume.restrict (Ioc 0 T))) (w : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (hU : Tendsto U atTop (𝓝 u)) (hW : Tendsto W atTop (𝓝 w))
    (hu : ∀ n, U n =ᵐ[volume.restrict (Ioc 0 T)] fun t => ∫ s in 0..t, v n s)
    (hw : ∀ n, W n =ᵐ[volume.restrict (Ioc 0 T)] fun t => hilbertPivotMass S (v n t)) :
    ∃ g : C(Icc (0 : ℝ) T,H), g ⟨0,le_rfl,hT⟩ = 0 ∧
      (g,u) ∈ timeContinuousImageGraph hT S ∧
      ∀ t, ‖g t‖^2 ≤ 2*‖u‖*‖w‖ := by
  let μ := volume.restrict (Ioc 0 T)
  let G (n : ℕ) := pivotPrimitivePath hT S (v n) (iv n)
  have hG : CauchySeq G := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hε₂ : 0 < ε/2 := by positivity
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.1 (hU.cauchySeq) (ε/2) hε₂
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.1 (hW.cauchySeq) (ε/2) hε₂
    refine ⟨max m n, fun i hi j hj => ?_⟩
    have hUi : ‖U i-U j‖ < ε/2 := by
      rw [← dist_eq_norm]
      exact hm i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj)
    have hWi : ‖W i-W j‖ < ε/2 := by
      rw [← dist_eq_norm]
      exact hn i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
    have hh : 2*‖U i-U j‖*‖W i-W j‖ < ε^2 := by
      have hh₀ := mul_le_mul hUi.le hWi.le (norm_nonneg _) hε₂.le
      nlinarith only [hh₀, sq_pos_of_pos hε]
    refine (pivotPrimitivePath_dist_le hT S (v i) (v j) (iv i) (iv j)
      (U i) (U j) (W i) (W j) (hu i) (hu j) (hw i) (hw j)).trans_lt ?_
    exact (Real.sqrt_lt' hε).2 hh
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hG
  let z : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hTrace : g z = 0 := by
    have h := ((continuous_eval_const z).continuousAt.tendsto).comp hg
    have he : (fun n => G n z) = fun _ => (0 : H) := by
      funext n
      change S (∫ s in 0..0, v n s) = 0
      rw [intervalIntegral.integral_same,map_zero]
    change Tendsto (fun n => G n z) atTop (𝓝 (g z)) at h
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let P : C(Icc (0 : ℝ) T,H) →L[ℝ] Lp H 2 μ := clampedContinuousTimeToLp hT
  let Q : Lp V 2 μ →L[ℝ] Lp H 2 μ := S.compLpL 2 μ
  have he (n : ℕ) : P (G n) = Q (U n) := by
    apply Lp.ext
    filter_upwards [clampedContinuousTimeToLp_ae hT (G n), S.coeFn_compLpL (U n), hu n,
      ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc]
      with t h₀ h₁ h₂ ht
    change P (G n) t = _ at h₀
    change Q (U n) t = _ at h₁
    rw [h₀,h₁,h₂]
    change S (∫ s in 0..(clampTimeInterval hT t : ℝ), v n s) = _
    rw [clampTimeInterval_apply_of_mem hT (Ioc_subset_Icc_self ht)]
  have hg' := P.continuous.continuousAt.tendsto.comp hg
  have hu' := Q.continuous.continuousAt.tendsto.comp hU
  have heq := tendsto_nhds_unique hg' (hu'.congr fun n => (he n).symm)
  refine ⟨g,hTrace,(mem_timeContinuousImageGraph_iff hT S g u).2 ?_, ?_⟩
  · exact (clampedContinuousTimeToLp_ae hT g).symm.trans
      ((show P g = Q u from heq) ▸ S.coeFn_compLpL u)
  · intro t
    have ht : Tendsto (fun n => G n t) atTop (𝓝 (g t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hg
    have hNorm := (ht.norm).pow 2
    have hPair := ((tendsto_const_nhds (x := (2 : ℝ))).mul hU.norm).mul hW.norm
    exact le_of_tendsto_of_tendsto hNorm hPair (Eventually.of_forall fun n =>
      pivotPrimitive_norm_sq_le hT S (v n) (iv n) (U n) (W n) (hu n) (hw n) t)

end DufetelleMath.Analysis
