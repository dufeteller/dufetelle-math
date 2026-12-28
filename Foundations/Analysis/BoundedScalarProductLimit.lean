/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerScalarMultiplication
import Foundations.Analysis.BochnerSquareDominatedConvergence

/-! Strong convergence of a varying bounded scalar multiplier on square-integrable states. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- Uniformly bounded scalar multipliers that converge almost everywhere
pass to the strong limit on strongly convergent square-integrable states. -/
theorem tendsto_bochnerScalarMul_two_of_ae {α ι X : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → Lp ℝ ⊤ μ) (b : Lp ℝ ⊤ μ) (u : ι → Lp X 2 μ) (v : Lp X 2 μ)
    {K : ℝ} (hB : ∀ᶠ i in l, ‖a i‖ ≤ K) (hb : ‖b‖ ≤ K)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun i => a i x) l (𝓝 (b x))) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => bochnerScalarMul (a i) (u i)) l (𝓝 (bochnerScalarMul b v)) := by
  let M := bochnerScalarMul (p := 2) (μ := μ) (X := X)
  let F (i : ι) (x : α) := a i x • v x
  let g (x : α) := (2*K)^2*‖v x‖^2
  have hI : Integrable g μ := by
    have H := (Lp.memLp v).norm
    have hSq : Integrable (fun x => ‖v x‖^2) μ := by
      exact (H.integrable_mul H).congr (ae_of_all _ fun x => by
        change ‖v x‖*‖v x‖ = ‖v x‖^2
        ring)
    exact hSq.const_mul _
  have hFix : Tendsto (fun i => M (a i) v) l (𝓝 (M b v)) := by
    apply tendsto_Lp_two_of_dominated_convergence _ _ F g (fun i => (bochnerScalarMul_ae (a i) v).symm) hI
    · filter_upwards [hB] with i hi
      filter_upwards [bochnerScalarMul_ae b v,ae_norm_le_boundedBochnerClass (a i),ae_norm_le_boundedBochnerClass b]
        with x hx hA hB'
      change ‖a i x • v x-M b v x‖^2 ≤ g x
      rw [show M b v x = b x • v x from hx,← sub_smul,norm_smul]
      have hD : ‖a i x-b x‖ ≤ 2*K := (norm_sub_le _ _).trans
        ((add_le_add (hA.trans hi) (hB'.trans hb)).trans_eq (by ring))
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) 2).trans_eq
        (by simp only [g,mul_pow])
    · filter_upwards [ha,bochnerScalarMul_ae b v] with x hx he
      change M b v x = b x • v x at he
      rw [he]
      exact hx.smul tendsto_const_nhds
  have hSmall : Tendsto (fun i => M (a i) (u i-v)) l (𝓝 0) := by
    have h0 : Tendsto (fun i => K*‖u i-v‖) l (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using (hu.sub (tendsto_const_nhds (x := v))).norm.const_mul K
    apply squeeze_zero_norm' _ h0
    filter_upwards [hB] with i hi
    exact (norm_bochnerScalarMul_le (a i) (u i-v)).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hs := hSmall.add hFix
  have he (i : ι) : M (a i) (u i-v)+M (a i) v = M (a i) (u i) := by
    rw [map_sub,sub_add_cancel]
  simpa only [he,zero_add,M] using hs

end DufetelleMath.Analysis
