/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedDerivative

/-!
# Time endpoints of mollified price laws including singular initial prices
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


theorem endpoint {u : ℝ → ℝ} (hc : Continuous u) (hs : HasCompactSupport u)
    (Q : ℝ → ProbabilityMeasure ℝ) (s : ℝ) :
    Tendsto (fun n => ∫ x, base (mesh n) Q (s,x)*u x) atTop
      (𝓝 (∫ x, u x ∂(Q s : Measure ℝ))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) (ε/2) (half_pos hp)
  filter_upwards [mesh_limit.eventually (gt_mem_nhds hr)] with n hn
  have h := mesh_pos n
  let k := kernel (mesh n)
  have he := scalarMeasureConvolution_test_duality (Q s) k (fun _ => 1) u
    (kernel_smooth _).continuous (kernel_compact h) measurable_const 1 (by simp) hc hs
  simp only [one_mul] at he
  let v (y : ℝ) := ∫ x, k (x-y)*u x
  have hv (y : ℝ) : ‖v y - u y‖ ≤ ε/2 := by
    have hm : (∫ x, k (x-y)) = 1 :=
      (integral_sub_right_eq_self k y).trans (kernel_mass h)
    have hi : Integrable (fun x => k (x-y)) := (kernel_integrable h).comp_sub_right y
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
    have hj := hi.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)
    have hz : (∫ x, k (x-y)*u y) = u y := by rw [integral_mul_const,hm,one_mul]
    unfold v
    rw [← hz,← integral_sub hj (hi.mul_const _)]
    refine (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_).trans_eq ?_
    · filter_upwards with x
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (kernel_nonneg h _)]
      by_cases hy : k (x-y) = 0
      · simp [k] at hy
        simp [k,hy]
      have hd : |x-y| ≤ mesh n := abs_le.mpr (kernel_support h (subset_tsupport _ hy))
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hu
        (show dist x y < r by rw [Real.dist_eq]; exact hd.trans_lt hn)).le) (kernel_nonneg h _)
    rw [integral_mul_const,hm,one_mul]
  have hi : Integrable u (Q s : Measure ℝ) := hc.integrable_of_hasCompactSupport hs
  have hm : Measurable v := (((kernel_smooth (mesh n)).continuous.measurable.comp
    (measurable_snd.sub measurable_fst)).mul (hc.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
  have hj : Integrable v (Q s : Measure ℝ) :=
    ((integrable_const (ε/2)).mono' (hm.sub hc.measurable).aestronglyMeasurable
      (ae_of_all _ hv)).add hi |>.congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  rw [dist_eq_norm]
  erw [he,← integral_sub hj hi]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (integrable_const (ε/2)) (ae_of_all _ hv)) ?_
  simpa using half_lt_self hp

end Fisher

end
end LSV.Calibration.CIR
