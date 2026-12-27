/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakDerivativeSections
import LSV.ScalarBoundedTestApproximation

/-!
# Projection of a weak vertical derivative onto the factor marginal
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff

abbrev plane : Measure (ℝ × ℝ) := volume.prod volume

/-- The vertical part of W¹,¹ tested on tensor products. -/
def VerticalDerivative (p D : ℝ × ℝ → ℝ) : Prop :=
  ∀ α β : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
    ContDiff ℝ ∞ β → HasCompactSupport β →
    (∫ z, D z * β z.2 * α z.1 ∂plane) = -(∫ z, p z * deriv β z.2 * α z.1 ∂plane)

def marginal (p : ℝ × ℝ → ℝ) (y : ℝ) := ∫ x, p (x,y)

variable {p D : ℝ × ℝ → ℝ}

theorem cutoff_limit (hi : Integrable p plane) :
    Tendsto (fun n => ∫ z, p z * coefficientFactorCutoff n z.1 ∂plane) atTop
      (𝓝 (∫ z, p z ∂plane)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖p z‖)
    (fun n => hi.aestronglyMeasurable.mul
      ((coefficientFactorCutoff n).continuous.measurable.comp measurable_fst).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [norm_mul,Real.norm_eq_abs (coefficientFactorCutoff n z.1),
      abs_of_nonneg (coefficientFactorCutoff n).nonneg]
    exact mul_le_of_le_one_right (norm_nonneg _) (coefficientFactorCutoff n).le_one
  have hh := (scalarCutoffTest_jet_tendsto (fun _ => 1) z.1).1
  simpa only [scalarCutoffTest,mul_one] using hh.const_mul (p z)

theorem VerticalDerivative.project (h : VerticalDerivative p D)
    (hp : Integrable p plane) (hd : Integrable D plane)
    (β : ℝ → ℝ) (hb : ContDiff ℝ ∞ β) (hk : HasCompactSupport β) :
    (∫ y, marginal D y * β y) = -(∫ y, marginal p y * deriv β y) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hb.continuous
  have hc := (hb.continuous_deriv (by simp))
  obtain ⟨C,hC⟩ := hk.deriv.exists_bound_of_continuous hc
  have hi : Integrable (fun z => D z * β z.2) plane :=
    hd.mul_bdd (hb.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => hB z.2)
  have hj : Integrable (fun z => p z * deriv β z.2) plane :=
    hp.mul_bdd (hc.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => hC z.2)
  have he : (∫ z, D z * β z.2 ∂plane) = -(∫ z, p z * deriv β z.2 ∂plane) := by
    refine tendsto_nhds_unique (cutoff_limit hi) ((cutoff_limit hj).neg.congr'
      (Eventually.of_forall fun n => ?_))
    exact (h _ _ (coefficientFactorCutoff n).contDiff
      (coefficientFactorCutoff n).hasCompactSupport hb hk).symm
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj] at he
  simpa only [marginal,integral_mul_const] using he

theorem VerticalDerivative.representative (h : VerticalDerivative p D)
    (hp : Integrable p plane) (hd : Integrable D plane) :
    ∃ F : ℝ → ℝ, Continuous F ∧ marginal p =ᵐ[volume] F ∧ ∃ A : ℝ, ∀ y, |F y| ≤ A := by
  have hi : Integrable (marginal p) := hp.integral_prod_right
  have hj : Integrable (marginal D) := hd.integral_prod_right
  obtain ⟨c,he,ha,_⟩ := weak_derivative_has_ac_representative _ _ hi.locallyIntegrable
    hj.locallyIntegrable (h.project hp hd)
  refine ⟨_,?_,he,|c|+∫ x, ‖marginal D x‖,fun y => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply ((ha (x-1) (x+1)).continuousOn x (by
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩)).continuousAt
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  apply (abs_add_le ..).trans
  apply add_le_add (le_refl _)
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) hj.norm)


end
end LSV.Calibration.CIR
