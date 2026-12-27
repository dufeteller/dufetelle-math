/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyAveraging
import Mathlib.Analysis.Normed.Operator.Banach

/-! Evolution operators in the Bochner zero-trace graph. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Add a bounded measurable family of forms to the zero-trace time
derivative coordinate. -/
noncomputable def zeroTraceEvolutionOperator (J : V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ}
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C) :
    zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0 →L[ℝ]
      Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)) :=
  let μ := volume.restrict (Ioc 0 T)
  let F := V →L[ℝ] ℝ
  let D := ContinuousLinearMap.snd ℝ (Lp V 2 μ) (Lp F 2 μ)
  let U := ContinuousLinearMap.fst ℝ (Lp V 2 μ) (Lp F 2 μ)
  let B := lpOperatorFamily (p := 2) A hA C hC
  (D+B.comp U).comp (zeroTraceTimeGraph (μ := μ) J 0).subtypeL

/-- The Bochner operator represents the weak evolution equation almost everywhere. -/
theorem zeroTraceEvolutionOperator_ae (J : V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ}
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (U : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    zeroTraceEvolutionOperator J A hA C hC U
      =ᵐ[volume.restrict (Ioc 0 T)] fun t => U.val.2 t + A t (U.val.1 t) := by
  let B := lpOperatorFamily (p := 2) A hA C hC
  change (U.val.2 + B U.val.1) =ᵐ[_] _
  refine (Lp.coeFn_add U.val.2 (B U.val.1)).trans ?_
  filter_upwards [lpOperatorFamily_coe A hA C hC U.val.1] with t h
  change B U.val.1 t = _ at h
  rw [Pi.add_apply, h]

/-- A square-integrable state satisfying the integrated weak evolution
equation is an actual preimage in the zero-trace Bochner graph. -/
theorem exists_zeroTraceEvolutionOperator_preimage (J : V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ}
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T))) (u : ℝ → V)
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (hWeak : ∀ᵐ t ∂volume.restrict (Ioc 0 T), J (u t) =
      ∫ s in 0..t, (F s - A s (u s)) ∂volume.restrict (Ioc 0 T)) :
    ∃ U : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0,
      zeroTraceEvolutionOperator J A hA C hC U = F := by
  let μ := volume.restrict (Ioc 0 T)
  let U := hu.toLp u
  let B := lpOperatorFamily (p := 2) A hA C hC
  let W := F - B U
  have hW : W =ᵐ[μ] fun t => F t-A t (u t) := by
    filter_upwards [Lp.coeFn_sub F (B U), lpOperatorFamily_coe A hA C hC U, hu.coeFn_toLp]
      with t ht hbt hut
    change B U t = _ at hbt
    rw [ht, Pi.sub_apply, hbt, hut]
  have hG : (U,W) ∈ zeroTraceTimeGraph (μ := μ) J 0 := by
    refine (mem_zeroTraceTimeGraph J 0 U W).2 ?_
    filter_upwards [hWeak, hu.coeFn_toLp] with t ht hut
    change J (U t) = _
    rw [hut, ht]
    exact intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hW.symm)
  refine ⟨⟨(U,W),hG⟩,?_⟩
  change W+B U = F
  exact sub_add_cancel _ _

/-- A uniform Gårding inequality bounds both coordinates of the zero-trace
evolution graph in terms of the measured dual source. -/
theorem norm_zeroTraceEvolutionOperator_graph_le
    (J : V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ}
    (hSymm : ∀ x y, J x y = J y x) (hPos : ∀ x, 0 ≤ J x x)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ u, κ * ‖u‖^2 ≤ A t u u + k/2 * J u u)
    (U : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    ‖U‖ ≤ max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ) *
      ‖zeroTraceEvolutionOperator J A hA C hC U‖ := by
  let B := lpOperatorFamily (p := 2) A hA C hC
  let F := zeroTraceEvolutionOperator J A hA C hC U
  let c := Real.exp (k*T)/κ
  have hsource : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      κ * ‖U.val.1 t‖ ^ 2 ≤ F t (U.val.1 t) - U.val.2 t (U.val.1 t) +
        k/2 * J (U.val.1 t) (U.val.1 t) := by
    filter_upwards [hG, zeroTraceEvolutionOperator_ae J A hA C hC U] with t ht hF
    let u := U.val.1 t
    change F t = _ at hF
    change _ ≤ F t u - U.val.2 t u + _
    rw [hF, add_apply, add_sub_cancel_left]
    exact ht u
  have hu : ‖U.val.1‖ ≤ c*‖F‖ :=
    norm_zeroTraceTimeGraph_value_le_of_coercive_pairing J hk hκ hSymm hPos U F hsource
  have he : F = U.val.2+B U.val.1 := rfl
  have hw : U.val.2 = F - B U.val.1 := by rw [he, add_sub_cancel_right]
  have hb : ‖B U.val.1‖ ≤ C*‖U.val.1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [lpOperatorFamily_coe A hA C hC U.val.1, hC] with t ht hbt
    change B U.val.1 t = _ at ht
    rw [ht]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hbt (norm_nonneg _))
  have hd : ‖U.val.2‖ ≤ (1+(C : ℝ)*c)*‖F‖ := by
    rw [hw]
    calc
      _ ≤ ‖F‖+‖B U.val.1‖ := norm_sub_le _ _
      _ ≤ ‖F‖+C*(c*‖F‖) :=
        add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left hu C.coe_nonneg))
      _ = _ := by ring
  have hc : (C : ℝ)*Real.exp (k*T)/κ = (C : ℝ)*c := by
    dsimp [c]
    ring
  rw [hc]
  change max ‖U.val.1‖ ‖U.val.2‖ ≤ max c (1+(C : ℝ)*c)*‖F‖
  exact max_le (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- The Gårding estimate makes the time evolution operator injective
with closed range in the Bochner dual source space. -/
theorem zeroTraceEvolutionOperator_injective_isClosed_range [CompleteSpace V]
    (J : V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ}
    (hSymm : ∀ x y, J x y = J y x) (hPos : ∀ x, 0 ≤ J x x)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ u, κ * ‖u‖^2 ≤ A t u u + k/2 * J u u) :
    let O := zeroTraceEvolutionOperator J A hA C hC
    Function.Injective O ∧ IsClosed (range O) := by
  intro O
  let M : ℝ≥0 := ⟨max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ), by positivity⟩
  let : CompleteSpace (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :=
    completeSpace_zeroTraceTimeGraph J 0
  have hAnti : AntilipschitzWith M O := O.antilipschitz_of_bound fun u =>
    norm_zeroTraceEvolutionOperator_graph_le J hSymm hPos A hA C hC hκ hk hG u
  exact ⟨hAnti.injective, hAnti.isClosed_range O.uniformContinuous⟩

end DufetelleMath.Analysis
