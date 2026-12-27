/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherBudget

/-!
# Sharp time weights from the dyadic scalar score estimates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}


variable {j C : ℝ} {f : ℝ → ℝ}

theorem powers (h : V5.ScoreBands T j C f) (hT : 0 < T) {b : ℝ}
    (hb : 0 ≤ b) (hj : 0 < b+(1-j/2)) :
    Integrable (fun t => t^b*f t) (times T) := by
  let τ (n : ℕ) := T/2 * (1/2:ℝ)^n
  let S (n : ℕ) := Ioc (τ n) (2*τ n)
  have hτ (n : ℕ) : 0 < τ n := by unfold τ; positivity
  have hτ' (n : ℕ) : 2*τ n ≤ T := by
    unfold τ
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))
  have cover : Ioc 0 T ⊆ ⋃ n, S n := by
    intro t ht
    have tend : Tendsto τ atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1:ℝ)/2 < 1)).const_mul (T/2)
    obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds ht.1)).exists
    induction n with
    | zero => exact mem_iUnion.mpr ⟨0,hn,ht.2.trans_eq (by simp [τ]; ring)⟩
    | succ n ih =>
      rcases lt_or_ge (τ n) t with hh|hh
      · exact ih hh
      exact mem_iUnion.mpr ⟨n+1,hn,hh.trans_eq (by unfold τ; rw [pow_succ]; ring)⟩
  let a := b+(1-j/2)
  have hh (n : ℕ) :
      IntegrableOn (fun t => t^b*f t) (S n) ∧
      (∫ t in S n, ‖t^b*f t‖) ≤ 2^b*C*(τ n)^a := by
    obtain ⟨hi,hl⟩ := h _ (hτ n) (hτ' n)
    have hc := hi.norm.const_mul ((2*τ n)^b)
    have hp : ∀ᵐ t ∂volume.restrict (S n), ‖t^b*f t‖ ≤ (2*τ n)^b*‖f t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := (hτ n).le.trans ht.1.le
      rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg ht' _)]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow ht' ht.2 hb) (norm_nonneg _)
    have hv := hc.mono' ((measurable_id.pow_const b).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) hp
    refine ⟨hv,(integral_mono_ae hv.norm hc hp).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hl (by have := hτ n; positivity)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hτ n).le,show a = b+(1-j/2) from rfl,
      Real.rpow_add (hτ n)]
    ring
  have ha : 0 < a := hj
  have hg := summable_geometric_of_lt_one
    (by positivity : 0 ≤ (1/2:ℝ)^a) (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  have hs : Summable (fun n => (τ n)^a) := by
    refine (hg.mul_left ((T/2)^a)).congr fun n => ?_
    unfold τ
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
  exact (integrableOn_iUnion_of_summable_integral_norm (s := S) (fun n => (hh n).1)
    (.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => (hh n).2) (hs.mul_left (2^b*C)))).mono_set cover

end Fisher

end
end LSV.Calibration.CIR
