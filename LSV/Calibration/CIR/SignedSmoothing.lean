/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedCompact

/-!
# Strong convergence for the full price flux against bounded measurable tests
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

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}

variable (hQ : Continuous Q)


theorem signed_L1 (hf : Measurable f) (hi : Integrable f (occupation T Q hQ)) (hδ : 0 < δ) :
    Integrable (smoothed Q f δ) (plane T) :=
  (average_integral hQ (kernel_smooth _).continuous.measurable (kernel_integrable hδ) hf hi).1

theorem signed_limit_at {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hr : Tendsto ρ atTop (𝓝 0))
    (hf : Measurable f) (hi : Integrable f (occupation T Q hQ)) :
    Tendsto (fun n => gap T (smoothed Q f (ρ n)) (exactDensity q f)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  obtain ⟨g,hs,hb,ha,hj⟩ := hi.exists_hasCompactSupport_integral_sub_le
    (show (0:ℝ) < ε/3 by positivity)
  simp only [Real.norm_eq_abs] at hb
  filter_upwards [(smooth_compact_at q hQ hρ hr ha hs).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))] with n hn
  have ht := signed_L1 hQ hf hi (hρ n)
  have hu := signed_L1 hQ ha.measurable hj (hρ n)
  have hv : Integrable (exactDensity q g) (plane T) := (density_transfer q hQ g).1.mp hj
  have hw : Integrable (exactDensity q f) (plane T) := (density_transfer q hQ f).1.mp hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ gap T _ _ from
    integral_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (gap_triangle ht hu hw) ?_
  refine lt_of_le_of_lt (add_le_add ((contract hQ (hρ n) hf ha.measurable hi hj).trans hb)
    (gap_triangle hu hv hw)) ?_
  rw [exact_gap q hQ]
  change gap T _ _ < ε/3 at hn
  linarith

theorem signed_limit (hf : Measurable f) (hi : Integrable f (occupation T Q hQ)) :
    Tendsto (fun n => gap T (smoothed Q f (mesh n)) (exactDensity q f)) atTop (𝓝 0) :=
  signed_limit_at q hQ mesh_pos mesh_limit hf hi

include q in
theorem signed_test (hf : Measurable f) (hi : Integrable f (occupation T Q hQ)) (hb : Bdd b) :
    Tendsto (fun n => ∫ z, smoothed Q f (mesh n) z*b z ∂plane T) atTop
      (𝓝 (∫ z, f z*b z ∂occupation T Q hQ)) := by
  obtain ⟨B,_,hh⟩ := hb.bound
  have he := (signed_limit q hQ hf hi).mul_const B
  rw [zero_mul] at he
  have hu : Integrable (exactDensity q f) (plane T) := (density_transfer q hQ f).1.mp hi
  rw [(density_transfer q hQ _).2]
  simp_rw [← mul_assoc]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
  have hv := signed_L1 hQ hf hi (mesh_pos n)
  have hw := hb.meas.aestronglyMeasurable (μ := plane T)
  rw [dist_eq_norm]
  erw [← integral_sub (hv.mul_bdd hw (ae_of_all _ hh)) (hu.mul_bdd hw (ae_of_all _ hh))]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (((hv.sub hu).abs).mul_const B) ?_) ?_
  · filter_upwards with z
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hh z) (norm_nonneg _)
  rw [integral_mul_const]
  exact hn

end Fisher

end
end LSV.Calibration.CIR
