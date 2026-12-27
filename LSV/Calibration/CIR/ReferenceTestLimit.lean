/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceTest

/-!
# Distributional limit of the smoothed temporal derivative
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

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable (φ : scalarCompactTests) {θ : ℝ → ℝ} (hc : ContDiff ℝ ∞ θ)
  (hk : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioo 0 d.T)


include hc hk hs hQ in
theorem rate_test (hδ : 0 < δ) :
    (∫ z, rate H Q δ z * tensor φ θ z ∂plane d.T) =
      -(∫ z, base δ Q z * tensor φ (deriv θ) z ∂plane d.T) := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2.continuous
  have ha := bounded_product (rate_bdd H hQ hδ)
    (tensor_integrable (T := d.T) φ hc.continuous hk)
  have hb := bounded_product (V5.average_bdd hQ.1 (kernel_smooth δ).continuous
    (kernel_compact hδ) (Bdd.const 1)) (tensor_integrable (T := d.T) φ hd hk.deriv)
  unfold base
  rw [plane,integral_prod_symm _ ha,integral_prod_symm _ hb,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hg : IntegrableOn (fun s => rate H Q δ (s,x)) (Icc 0 d.T) :=
    (rate_bdd H hQ hδ).integrable (measurable_id.prodMk measurable_const)
  have hh := Score.weak_primitive (F := fun t => base δ Q (t,x)) d.T_pos hg
    (fun _ ht => primitive H hQ (kernel_smooth δ) (kernel_compact hδ) x ht) θ hc hs
  have hl (g u : ℝ → ℝ) (hu : tsupport u ⊆ Ioo 0 d.T) :
      (∫ t, g t * tensor φ u (t,x) ∂times d.T) = (∫ t, g t*u t)*φ x := by
    simp only [tensor,← mul_assoc,integral_mul_const]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => ht (Ioo_subset_Ioc_self (hu h))))
  exact (hl (fun t => rate H Q δ (t,x)) θ hs).trans (by
    rw [hh,neg_mul]
    exact congrArg Neg.neg (hl (fun t => base δ Q (t,x)) (deriv θ)
      (tsupport_deriv_subset.trans hs)).symm)

theorem bounded_test_limit (hQ : Continuous Q) {u : Field} (hu : Bdd u) :
    Tendsto (fun n => ∫ z, base (mesh n) Q z * u z ∂plane d.T) atTop
      (𝓝 (∫ z, q.q z * u z ∂plane d.T)) := by
  obtain ⟨B,hb,hh⟩ := hu.bound
  have he := (smooth_convergence q hQ (unit d.T)).mul_const B
  simp only [exactDensity,mul_one,zero_mul] at he
  have hi : Integrable q.q (plane d.T) := by
    exact (exact_integrable q hQ (unit d.T)).congr (ae_of_all _ fun _ => mul_one _)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
  have hj : Integrable (base (mesh n) Q) (plane d.T) := smooth_integrable hQ (unit d.T) (mesh_pos n)
  have ha : Integrable (fun z => base (mesh n) Q z*u z) (plane d.T) :=
    hj.mul_bdd hu.meas.aestronglyMeasurable (ae_of_all _ hh)
  have hc' : Integrable (fun z => q.q z*u z) (plane d.T) :=
    hi.mul_bdd hu.meas.aestronglyMeasurable (ae_of_all _ hh)
  rw [dist_eq_norm,← integral_sub ha hc']
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (((hj.sub hi).abs).mul_const B) ?_) ?_
  · filter_upwards with z
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hh z) (norm_nonneg _)
  rw [integral_mul_const]
  exact hn

end Fisher

end
end LSV.Calibration.CIR
