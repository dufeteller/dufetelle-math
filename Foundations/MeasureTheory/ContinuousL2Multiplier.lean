/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BoundedRealLpMultiplier
import Foundations.Analysis.BochnerSquareDominatedConvergence

/-! Continuity of a pointwise continuous family of bounded multipliers acting on L² paths. -/

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MeasureTheory

open DufetelleMath.Analysis

variable {α T : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace T] [FirstCountableTopology T]
    {b : T → α → ℝ} {C : ℝ} {v : T → Lp ℝ 2 μ}

/-- With a common essential bound, pointwise time continuity almost everywhere
suffices for strong continuity on every continuous L² path. -/
theorem continuous_boundedRealLpMultiplier_apply_ae
    (hm : ∀ t, AEStronglyMeasurable (b t) μ)
    (hb : ∀ t, ∀ᵐ z ∂μ, ‖b t z‖ ≤ C)
    (hc : ∀ᵐ z ∂μ, Continuous (fun t => b t z)) (hv : Continuous v) :
    Continuous (fun t => boundedRealLpMultiplier (hm t) (hb t) (v t)) := by
  let M (t : T) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := boundedRealLpMultiplier (hm t) (hb t)
  have he (t : T) (u : Lp ℝ 2 μ) : M t u =ᵐ[μ] fun z => b t z * u z :=
    boundedRealLpMultiplier_ae (hm t) (hb t) u
  apply continuous_iff_continuousAt.mpr
  intro s
  have hfix : Tendsto (fun t => M t (v s)) (𝓝 s) (𝓝 (M s (v s))) := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v s))).mp
      (Lp.memLp (v s))
    refine tendsto_Lp_two_of_dominated_convergence _ _ (fun t z => b t z * v s z)
      (fun z => (2*C)^2 * ‖v s z‖^2) (fun t => (he t (v s)).symm) (hi.const_mul _) ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      filter_upwards [he s (v s),hb t,hb s] with z hz ht hs
      have hd : ‖b t z - b s z‖ ≤ 2*C :=
        (norm_sub_le _ _).trans ((add_le_add ht hs).trans_eq (two_mul C).symm)
      rw [hz,← sub_mul,norm_mul,← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) 2
    · filter_upwards [hc,he s (v s)] with z hz heq
      rw [heq]
      exact (hz.continuousAt.tendsto).mul_const _
  have hrem : Tendsto (fun t => M t (v t - v s)) (𝓝 s) (𝓝 0) := by
    have hzero : Tendsto (fun t => C * ‖v t - v s‖) (𝓝 s) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using
        ((hv.tendsto s).sub (tendsto_const_nhds (x := v s))).norm.const_mul C
    apply squeeze_zero_norm' _ hzero
    refine Eventually.of_forall fun t => Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [he t (v t - v s),hb t] with z hz ht
    rw [hz,norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  show Tendsto (fun t => M t (v t)) (𝓝 s) (𝓝 (M s (v s)))
  simpa only [map_sub,sub_add_cancel,zero_add] using hrem.add hfix

/-- Bounded measurable slices continuous in time at each point multiply
continuous L² paths continuously. -/
theorem continuous_boundedRealLpMultiplier_apply
    (hm : ∀ t, Measurable (b t)) (hb : ∀ t z, ‖b t z‖ ≤ C)
    (hc : ∀ z, Continuous (fun t => b t z)) (hv : Continuous v) :
    Continuous (fun t => boundedRealLpMultiplier (μ := μ)
      (hm t).aestronglyMeasurable (ae_of_all _ (hb t)) (v t)) :=
  continuous_boundedRealLpMultiplier_apply_ae (b := b) (fun t => (hm t).aestronglyMeasurable)
    (fun t => ae_of_all _ (hb t)) (ae_of_all _ hc) hv

end DufetelleMath.MeasureTheory
