/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyWeight

/-!
# Strong convergence with all linearly growing multipliers
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))

include hi

omit hi in
theorem linear_limit (_hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ))) {c : Cylinder → ℝ} (hc : Measurable c)
    {C : ℝ} (hC : 0 < C) (hb : ∀ z : Cylinder, 0 < z.2 → |c z| ≤ C*(1+z.2)) :
    Strong (D.model P).cylinder (fun n z => c z * F.density (L.σ n) z) (fun z => c z*H.p z) := by
  have hi' := (F.U 0).F.linear_integrable hC hb hc H.measurable H.nonnegative (H.common_weight_budget).1
  have hj (n) : Integrable (fun z => c z*F.density (L.σ n) z) (D.model P).cylinder := (F.U 0).F.linear_integrable hC hb hc ((F.U (L.σ n)).h.measurable)
    ((F.U (L.σ n)).h.nonnegative) (common_weight_bound (F := F) (L.σ n)).1
  refine ⟨hi',hj,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let b := (F.U 0).F.totalBudget
  have ht : Tendsto (fun δ => δ*(b+b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const
        (b+b)
  obtain ⟨δ,hd,hδ⟩ := ((ht.eventually (gt_mem_nhds (half_pos he))).and self_mem_nhdsWithin).exists
  obtain ⟨K,hK,h⟩ := (F.U 0).F.linear_cut hC hb hδ
  filter_upwards [H.density.2.2.eventually (gt_mem_nhds (show 0 < ε/2/K by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have ha := ((H.density.2.1 n).sub H.density.1).abs
  have hw := common_weight_bound (F := F) (L.σ n)
  have hl := (H.common_weight_budget)
  have hg := hw.1.fun_add hl.1
  refine (integral_mono_ae ((hj n).sub hi').abs
    ((ha.const_mul K).fun_add (hg.const_mul δ)) ?_).trans_lt ?_
  · filter_upwards [(D.model P).ae_domain] with z hz
    simp only [Pi.sub_apply,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_right (h z hz.2) (abs_nonneg _)).trans ?_
    rw [add_mul,mul_assoc,← mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (le_of_lt hδ))
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ((F.U (L.σ n)).h.nonnegative _),
      abs_of_nonneg (H.nonnegative _)])
  rw [integral_add (ha.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hw.1 hl.1]
  exact (add_lt_add ((lt_div_iff₀' hK).mp hn)
    ((mul_le_mul_of_nonneg_left (add_le_add hw.2 hl.2) (le_of_lt hδ)).trans_lt hd)).trans_eq
      (add_halves _)

theorem weighted_density :
    Strong (D.model P).cylinder (fun n z => z.2 * F.density (L.σ n) z) (fun z => z.2*H.p z) :=
  H.linear_limit hi measurable_snd one_pos fun z hz => by rw [abs_of_pos hz]; linarith

theorem normalized :
    Strong (D.model P).cylinder
      (fun n z => (D.data P).normalized (point z)*pn L n z)
      (fun z => (D.data P).normalized (point z)*H.p z) := by
  let a := (D.data P).scale.c (0,0)
  have ha : 0 < a := (D.data P).scale.positive _
  refine H.linear_limit hi ((D.data P).measurable_normalized.comp measurable_point)
    (inv_pos.mpr ha) (fun z hz => ?_)
  change |z.2/a| ≤ a⁻¹*(1+z.2)
  rw [abs_of_pos (div_pos hz ha),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.le

theorem drift :
    Strong (D.model P).cylinder (fun n => (D.data P).driftFlux (pn L n))
      ((D.data P).driftFlux H.p) := by
  have hk := P.hk
  have ht := P.ht
  refine H.linear_limit hi ((D.data P).mb.comp measurable_point)
    (show 0 < P.κ*(1+P.θ) by positivity) (fun z hz => ?_)
  change |P.κ*(P.θ-z.2)| ≤ _
  rw [abs_mul,abs_of_pos hk,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos ht,abs_of_pos hz]
  nlinarith

theorem variance :
    Strong (D.model P).cylinder (fun n => (D.data P).factorFlux (pn L n))
      ((D.data P).factorFlux H.p) := by
  refine H.linear_limit hi (((D.data P).meta'.pow_const 2).comp measurable_point)
    (sq_pos_of_pos P.hs) (fun z hz => ?_)
  change |(P.σ*√z.2)^2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt hz.le]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
