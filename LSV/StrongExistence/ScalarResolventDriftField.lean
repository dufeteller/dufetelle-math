/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarResolventEnergyPairing
import LSV.ScalarResolventDensityTime
import LSV.ScalarResolventTimeL1
import LSV.ScalarResolventDifferenceTime

/-! The explicit drift field in the scalar resolvent equation. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
set_option autoImplicit false

namespace LSV

/-- Minus the spatial derivative of the symmetric resolvent of a drift
flux. Both one-sided kernels already have an L² bound. -/
noncomputable def scalarResolventDriftField (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((∫ y, scalarResolventFeature x y * f y) - scalarResolventAdjoint f x) / 2

/-- Two reflected instances of the existing time-field operator give
the new drift time field. The local flux terms cancel. -/
theorem scalarResolventDriftField_eq_reflected (f : ℝ → ℝ) (x : ℝ) :
    scalarResolventDriftField f x =
      scalarResolventTimeField (fun y => f (-y)) (-x) - scalarResolventTimeField f x := by
  simp only [scalarResolventDriftField,scalarResolventTimeField,scalarResolventAdjoint_reflect,neg_neg]
  ring

theorem scalarResolventDriftField_sub (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    scalarResolventDriftField (fun y => f y - g y) x =
      scalarResolventDriftField f x - scalarResolventDriftField g x := by
  simp only [scalarResolventDriftField_eq_reflected]
  rw [scalarResolventTimeField_sub _ _ hf.comp_neg hg.comp_neg,
    scalarResolventTimeField_sub _ _ hf hg]
  ring

theorem scalarResolventDriftField_joint_measurable (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun z : ℝ × ℝ => scalarResolventDriftField (fun y => f (z.1,y)) z.2) := by
  simp_rw [scalarResolventDriftField_eq_reflected]
  let r := fun z : ℝ × ℝ => (z.1,-z.2)
  have hr : Measurable r := measurable_fst.prodMk measurable_snd.neg
  exact ((scalarResolventTimeField_joint_measurable (f ∘ r) (hf.comp hr)).comp hr).sub
    (scalarResolventTimeField_joint_measurable f hf)

theorem scalarResolventDriftField_spacetime_integrable (f : ℝ × ℝ → ℝ)
    (τ : Measure ℝ) [SFinite τ] (hf : Measurable f) (hi : Integrable f (τ.prod volume)) :
    Integrable (fun z : ℝ × ℝ => scalarResolventDriftField (fun y => f (z.1,y)) z.2)
      (τ.prod volume) := by
  simp_rw [scalarResolventDriftField_eq_reflected]
  let r := fun z : ℝ × ℝ => (z.1,-z.2)
  have hm : MeasurePreserving r (τ.prod volume) (τ.prod volume) :=
    (MeasurePreserving.id τ).prod (Measure.measurePreserving_neg volume)
  have hir := hm.integrable_comp_of_integrable hi
  have hL := scalarResolventTimeField_spacetime_L1 _ τ (hf.comp hm.measurable) hir
  exact (hm.integrable_comp_of_integrable hL).sub (scalarResolventTimeField_spacetime_L1 f τ hf hi)

theorem scalarResolventDriftField_spacetime_memLp_two (f : ℝ × ℝ → ℝ)
    (τ : Measure ℝ) [SFinite τ] (hf : Measurable f)
    (hi : Integrable f (τ.prod volume)) (h₂ : MemLp f 2 (τ.prod volume)) :
    MemLp (fun z : ℝ × ℝ => scalarResolventDriftField (fun y => f (z.1,y)) z.2)
      2 (τ.prod volume) := by
  simp_rw [scalarResolventDriftField_eq_reflected]
  let r := fun z : ℝ × ℝ => (z.1,-z.2)
  have hm : MeasurePreserving r (τ.prod volume) (τ.prod volume) :=
    (MeasurePreserving.id τ).prod (Measure.measurePreserving_neg volume)
  have hir := hm.integrable_comp_of_integrable hi
  have hL := scalarResolventTimeField_spacetime_memLp_two (f ∘ r) τ (hf.comp hm.measurable)
    hir.prod_right_ae (h₂.comp_measurePreserving hm)
  exact (hL.comp_measurePreserving hm).sub
    (scalarResolventTimeField_spacetime_memLp_two f τ hf hi.prod_right_ae h₂)

theorem scalarResolventDriftField_memLp_two (f : ℝ → ℝ)
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (scalarResolventDriftField f) 2 volume := by
  have ha := scalarResolventAdjoint_square_contraction f hf hf₂.integrable_sq
  have hh := scalarResolventFeature_square_contraction f hf hf₂.integrable_sq
  have hA : AEStronglyMeasurable (scalarResolventAdjoint f) volume :=
    ((scalarResolventFeature_measurable.comp measurable_swap).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hF : AEStronglyMeasurable (fun x => ∫ y, scalarResolventFeature x y * f y) volume :=
    (scalarResolventFeature_measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hap := (memLp_two_iff_integrable_sq hA).mpr ha.1
  have hfp := (memLp_two_iff_integrable_sq hF).mpr hh.1
  have hh := (hfp.sub hap).const_mul ((2 : ℝ)⁻¹)
  have he : scalarResolventDriftField f =
      fun x => (2 : ℝ)⁻¹ * ((∫ y, scalarResolventFeature x y * f y) - scalarResolventAdjoint f x) := by
    funext x
    simp only [scalarResolventDriftField, div_eq_mul_inv, mul_comm]
  exact he.symm ▸ hh

private theorem forward_resolvent_test_integrable (f φ : ℝ → ℝ) (hf : Integrable f) (hφ : Integrable φ) :
    Integrable (fun x => (∫ y, scalarResolventFeature x y * f y) * φ x) := by
  have hm : AEStronglyMeasurable (fun x => ∫ y, scalarResolventFeature x y * f y) volume :=
    (scalarResolventFeature_measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  simpa only [mul_comm] using hφ.mul_bdd hm (ae_of_all _ (fun x =>
    norm_integral_le_of_norm_le hf.norm (ae_of_all _ (fun y => by
      rw [norm_mul, Real.norm_eq_abs (scalarResolventFeature x y), abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (scalarResolventFeature_bounds _ _).2))))

/-- Test the drift field without differentiating the flux. -/
theorem scalarResolventDriftField_pairing (f φ : ℝ → ℝ) (hf : Integrable f)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, scalarResolventDriftField f x * φ x) =
      ∫ y, f y * scalarResolventTest (deriv φ) y := by
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hk
  let G := fun y => ∫ x, scalarResolventFeature y x * φ x
  let H := fun y => ∫ x, scalarResolventFeature x y * φ x
  have hAdj := scalarResolventAdjoint_test_integrable f φ hf hi
  have hFwd := forward_resolvent_test_integrable f φ hf hi
  have hG := forward_resolvent_test_integrable φ f hi hf
  have hH := scalarResolventAdjoint_test_integrable φ f hi hf
  have htest (y : ℝ) : (H y - G y) / 2 = scalarResolventTest (deriv φ) y := by
    have hrev : (fun x => scalarResolventFeature y x * φ x) =ᵐ[volume]
        (fun x => 2 * (scalarResolventKernel (y-x) * φ x) - scalarResolventFeature x y * φ x) := by
      filter_upwards [volume.ae_ne y] with x hx
      rw [scalarResolventFeature_reverse x y hx]
      ring
    have hK : Integrable (fun x => scalarResolventKernel (y-x) * φ x) := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, mul_comm] using hi.mul_bdd
        (scalarResolventKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ (fun x => by
          change ‖scalarResolventKernel (y-x)‖ ≤ (1/2 : ℝ)
          rw [Real.norm_eq_abs,abs_of_nonneg (scalarResolventKernel_bounds _).1]
          exact (scalarResolventKernel_bounds _).2))
    have hg : Integrable (fun x => scalarResolventFeature x y * φ x) := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, mul_comm] using hi.mul_bdd
        (scalarResolventFeature_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ (fun x => by
          change ‖scalarResolventFeature x y‖ ≤ (1 : ℝ)
          rw [Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
          exact (scalarResolventFeature_bounds _ _).2))
    have he : G y = 2 * scalarResolventTest φ y - H y := by
      change (∫ x, scalarResolventFeature y x * φ x) = _
      rw [integral_congr_ae hrev,integral_sub (hK.const_mul 2) hg,integral_const_mul,
        scalarResolventTest_reflected φ]
      congr 2
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change scalarResolventKernel (y-x) * φ x = scalarResolventKernel (x-y) * φ x
        simp only [scalarResolventKernel, abs_sub_comm y x])
    have hfirst := scalarResolventTest_first_order φ hφ hk y
    change scalarResolventTest φ y - scalarResolventTest (deriv φ) y = G y at hfirst
    linarith only [he,hfirst]
  simp_rw [scalarResolventDriftField, div_mul_eq_mul_div, sub_mul]
  rw [integral_div,integral_sub hFwd hAdj,scalarResolventAdjoint_pairing f φ hf hi,
    scalarResolventFeature_convolution_pairing f φ hf hi]
  have hG' : Integrable (fun y => f y * G y) := by simpa only [G,mul_comm] using hG
  have hH' : Integrable (fun y => f y * H y) := by simpa only [H,scalarResolventAdjoint,mul_comm] using hH
  change ((∫ y, f y * H y) - ∫ y, f y * G y) / 2 = _
  rw [← integral_sub hH' hG', ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change (f y * H y - f y * G y) / 2 = f y * scalarResolventTest (deriv φ) y
    rw [← htest y]
    ring)

/-- The spatial drift field has total variation at most twice that of
the flux. This follows from the same reflection used for its L² bound. -/
theorem scalarResolventDriftField_L1 (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (scalarResolventDriftField f) ∧
      (∫ x, ‖scalarResolventDriftField f x‖) ≤ 2 * ∫ x, ‖f x‖ := by
  have h := scalarResolventTimeField_L1 f hf
  have hr := scalarResolventTimeField_L1 (fun x => f (-x)) hf.comp_neg
  let G := fun x => scalarResolventTimeField (fun y => f (-y)) (-x)
  have hG : Integrable G := hr.1.comp_neg
  have he : scalarResolventDriftField f = G - scalarResolventTimeField f := by
    funext x
    exact scalarResolventDriftField_eq_reflected f x
  rw [he]
  refine ⟨hG.sub h.1,?_⟩
  have hb := integral_mono (hG.sub h.1).norm (hG.norm.add h.1.norm)
    (fun x => norm_sub_le (G x) (scalarResolventTimeField f x))
  simp only [Pi.add_apply,Pi.sub_apply] at hb
  rw [integral_add hG.norm h.1.norm] at hb
  have hGb : (∫ x, ‖G x‖) ≤ ∫ x, ‖f x‖ := by
    calc
      _ = ∫ x, ‖scalarResolventTimeField (fun y => f (-y)) x‖ :=
        integral_neg_eq_self (fun x => ‖scalarResolventTimeField (fun y => f (-y)) x‖) volume
      _ ≤ ∫ x, ‖f (-x)‖ := hr.2
      _ = _ := integral_neg_eq_self (fun x => ‖f x‖) volume
  exact hb.trans (by linarith only [hGb,h.2])

/-- The adjoint drift term evaluated against the actual density is
the gradient of its resolvent potential. -/
theorem scalarResolventDriftField_self_pairing
    (μ : ProbabilityMeasure ℝ) (p f : ℝ → ℝ)
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hpi : Integrable p) (hf : Integrable f)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ)) :
    (∫ x, scalarResolventDriftField f x * p x) =
      ∫ x, f x * scalarResolventPotentialGradient μ x := by
  let G := fun y => ∫ x, scalarResolventFeature y x * p x
  let H := fun y => ∫ x, scalarResolventFeature x y * p x
  have hA := scalarResolventAdjoint_test_integrable f p hf hpi
  have hF := forward_resolvent_test_integrable f p hf hpi
  have hG := forward_resolvent_test_integrable p f hpi hf
  have hH := scalarResolventAdjoint_test_integrable p f hpi hf
  have hpair (y : ℝ) : (H y - G y) / 2 = scalarResolventPotentialGradient μ y := by
    have hg : G y = scalarResolventTransportPotential μ y :=
      scalarResolvent_density_transport μ p hp hp0 hpi hμ y
    have hh : H y = scalarResolventFeaturePotential μ y := by
      unfold scalarResolventFeaturePotential
      rw [← hμ, integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp0)]
      exact integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
    rw [hg,hh]
    unfold scalarResolventTransportPotential scalarResolventPotentialGradient
    ring
  simp_rw [scalarResolventDriftField, div_mul_eq_mul_div, sub_mul]
  rw [integral_div,integral_sub hF hA,scalarResolventFeature_convolution_pairing f p hf hpi,
    scalarResolventAdjoint_pairing f p hf hpi]
  have hG' : Integrable (fun y => f y * G y) := by simpa only [G,mul_comm] using hG
  have hH' : Integrable (fun y => f y * H y) := by simpa only [H,scalarResolventAdjoint,mul_comm] using hH
  change ((∫ y, f y * H y) - ∫ y, f y * G y) / 2 = _
  rw [← integral_sub hH' hG', ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change (f y * H y - f y * G y) / 2 = f y * _
    rw [← hpair y]
    ring)

/-- Pair the drift time field with the actual difference of two densities. -/
theorem scalarResolventDriftField_energy_pairing
    (μ ν : ProbabilityMeasure ℝ) (p r f : ℝ → ℝ)
    (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ x, 0 ≤ p x) (hr0 : ∀ x, 0 ≤ r x)
    (hpi : Integrable p) (hri : Integrable r) (hf : Integrable f)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ))
    (hν : volume.withDensity (fun x => ENNReal.ofReal (r x)) = (ν : Measure ℝ)) :
    (∫ x, scalarResolventDriftField f x * (p x-r x)) =
      ∫ x, f x * (scalarResolventPotentialGradient μ x - scalarResolventPotentialGradient ν x) := by
  have hi (s : ℝ → ℝ) (hs : Integrable s) :
      Integrable (fun x => scalarResolventDriftField f x * s x) := by
    simp_rw [scalarResolventDriftField, div_mul_eq_mul_div, sub_mul]
    exact ((forward_resolvent_test_integrable f s hf hs).sub
      (scalarResolventAdjoint_test_integrable f s hf hs)).div_const 2
  have hg (m : ProbabilityMeasure ℝ) :
      Integrable (fun x => f x * scalarResolventPotentialGradient m x) := by
    apply hf.mul_bdd (scalarResolventPotentialGradient_memLp_two m).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖scalarResolventPotentialGradient m x‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs,abs_le]
    unfold scalarResolventPotentialGradient
    have hF := scalarResolventFeaturePotential_bounds m x
    have hP := scalarResolventPotential_bounds m x
    constructor <;> linarith [hF.1,hF.2,hP.1,hP.2]
  simp_rw [mul_sub]
  rw [integral_sub (hi p hpi) (hi r hri),integral_sub (hg μ) (hg ν),
    scalarResolventDriftField_self_pairing μ p f hp hp0 hpi hf hμ,
    scalarResolventDriftField_self_pairing ν r f hr hr0 hri hf hν]

end LSV
