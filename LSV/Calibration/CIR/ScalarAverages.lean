/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ScoreSummability

/-!
# Scalar convolution estimates with integrable coefficient weights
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


def occupation (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (hQ : Continuous Q) :=
  times T ⊗ₘ narrowContinuousKernel Q hQ

instance occupation_finite (T : ℝ) (hQ : Continuous Q) :
    IsFiniteMeasure (occupation T Q hQ) := by unfold occupation; infer_instance

theorem scalar_integral (μ : Measure ℝ) [SFinite μ] (K f : ℝ → ℝ)
    (hKm : Measurable K) (hKi : Integrable K)
    (hfm : Measurable f) (hfi : Integrable f μ) :
    let G := fun x => ∫ y, K (x-y)*f y ∂μ
    Integrable G ∧ (∫ x, G x) = (∫ x, K x)*(∫ y, f y ∂μ) ∧
      (∫ x, ‖G x‖) ≤ (∫ x, ‖K x‖)*(∫ y, ‖f y‖ ∂μ) := by
  intro G
  let F : ℝ × ℝ→ℝ:=fun w=>K (w.2-w.1)*f w.1
  have hFm : Measurable F:=(hKm.comp (measurable_snd.sub measurable_fst)).mul
    (hfm.comp measurable_fst)
  have he : (fun y=>∫z,‖F (y,z)‖)=fun y=>(∫z,‖K z‖)*‖f y‖ := by
    funext y
    simp only [F,norm_mul]
    rw [integral_mul_const,integral_sub_right_eq_self (fun z : ℝ=>‖K z‖) y]
  have hi : Integrable F (μ.prod volume):=(integrable_prod_iff hFm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun y=>(hKi.comp_sub_right y).mul_const (f y)),by rw [he];exact hfi.norm.const_mul _⟩
  refine ⟨hi.integral_prod_right,?_,?_⟩
  · have ht := (integral_prod F hi).symm.trans (integral_prod_symm F hi)
    have hu (y : ℝ) : (∫ x, F (y,x)) = (∫ x, K x)*f y := by
      dsimp only [F]
      rw [integral_mul_const,integral_sub_right_eq_self]
    simp_rw [hu] at ht
    rw [integral_const_mul] at ht
    exact ht.symm
  calc
    _≤∫z,∫y,‖F (y,z)‖ ∂μ := integral_mono hi.integral_prod_right.norm
      hi.norm.integral_prod_right (fun z=>norm_integral_le_integral_norm _)
    _=∫y,(∫z,‖F (y,z)‖) ∂μ := (integral_integral_swap hi.norm).symm
    _=_:=by rw [show (fun y=>∫z,‖F (y,z)‖)=_ from he,integral_const_mul]


theorem average_integral (hQ : Continuous Q) (hm : Measurable k) (hi : Integrable k)
    (hf : Measurable f) (hj : Integrable f (occupation T Q hQ)) :
    Integrable (averageLaw Q k f) (plane T) ∧
    (∫ z, averageLaw Q k f z ∂plane T) = (∫ x, k x)*(∫ z, f z ∂occupation T Q hQ) := by
  have hg := scalarMeasureConvolution_joint_measurable Q hQ k hm f hf
  obtain ⟨ha,hb⟩ := (Measure.integrable_compProd_iff hj.aestronglyMeasurable).mp hj
  have hh := ha.mono fun t ht => scalar_integral (Q t : Measure ℝ) k
    (fun x => f (t,x)) hm hi (hf.comp (measurable_const.prodMk measurable_id)) ht
  have hc : Integrable (averageLaw Q k f) (plane T) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨hh.mono fun _ h => h.1,?_⟩
    refine (hb.const_mul (∫ x, ‖k x‖)).mono'
      hg.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [hh] with t ht
    exact (Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))).trans_le ht.2.2
  refine ⟨hc,?_⟩
  rw [plane,integral_prod _ hc,occupation,Measure.integral_compProd hj,← integral_const_mul]
  exact integral_congr_ae (hh.mono fun _ ht => ht.2.1)

end Fisher

end
end LSV.Calibration.CIR
