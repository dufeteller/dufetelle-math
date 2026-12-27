/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LinearCut

/-!
# Strong L¹ convergence with linear multipliers from superlinear confinement
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


theorem linear_limit {c : Cylinder → ℝ} (hc : Measurable c)
    {C : ℝ} (hC : 0 < C) (hb : ∀ z : Cylinder, 0 < z.2 → |c z| ≤ C*(1+z.2)) :
    Strong (D.model P).cylinder (fun n z => c z * F.density (L.σ n) z) (fun z => c z*L.p z) := by
  have hi := F.linear_integrable hC hb hc L.measurable L.nonnegative L.weight_budget.1
  have hj (n) := F.linear_integrable hC hb hc (F.measurable (L.σ n))
    (F.nonnegative _) (F.weight_bound _).1
  refine ⟨hi,hj,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let b := F.totalBudget
  have ht : Tendsto (fun δ => δ*(b+b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const
        (b+b)
  obtain ⟨δ,hd,hδ⟩ := ((ht.eventually (gt_mem_nhds (half_pos he))).and self_mem_nhdsWithin).exists
  obtain ⟨K,hK,h⟩ := F.linear_cut hC hb hδ
  filter_upwards [L.density.2.2.eventually (gt_mem_nhds (show 0 < ε/2/K by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have ha := ((L.density.2.1 n).sub L.density.1).abs
  have hw := F.weight_bound (L.σ n)
  have hl := L.weight_budget
  have hg := hw.1.fun_add hl.1
  refine (integral_mono_ae ((hj n).sub hi).abs
    ((ha.const_mul K).fun_add (hg.const_mul δ)) ?_).trans_lt ?_
  · filter_upwards [(D.model P).ae_domain] with z hz
    simp only [Pi.sub_apply,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_right (h z hz.2) (abs_nonneg _)).trans ?_
    rw [add_mul,mul_assoc,← mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (le_of_lt hδ))
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (F.nonnegative _ _),
      abs_of_nonneg (L.nonnegative _)])
  rw [integral_add (ha.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hw.1 hl.1]
  exact (add_lt_add ((lt_div_iff₀' hK).mp hn)
    ((mul_le_mul_of_nonneg_left (add_le_add hw.2 hl.2) (le_of_lt hδ)).trans_lt hd)).trans_eq
      (add_halves _)

theorem weighted_density :
    Strong (D.model P).cylinder (fun n z => z.2 * F.density (L.σ n) z) (fun z => z.2*L.p z) :=
  L.linear_limit measurable_snd one_pos fun z hz => by rw [abs_of_pos hz]; linarith

end Limit

end Sequence

end
end LSV.Calibration.CIR
