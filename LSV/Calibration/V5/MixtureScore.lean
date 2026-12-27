/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.WeightedHolder

/-!
# Uniform score costs for an arbitrary initial probability
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

variable {p s : ℝ}


variable {t : ℝ}

theorem mixed_slope (H : Elliptic a T) (hQ : PriceEquation a T Q)
    (ht : t ∈ Ioc 0 T) (hδ : 0 < δ) (y : ℝ) :
    slope Q δ (t,y) = ∫ x, kernelGrad a δ x (t,y) ∂(Q 0 : Measure ℝ) := by
  obtain ⟨hm,_,hl,_,_,_,_,_,_,_,_,_⟩ := H.kernel (ht.1.le.trans ht.2)
  let m := (Q 0 : Measure ℝ)
  let k := deriv (scalarScaledBump δ)
  let F (z : ℝ × ℝ) := start a z.1 (t,z.2) * k (y-z.2)
  have hc : Continuous k := (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2.continuous
  obtain ⟨C,hC⟩ := (bump_compact hδ).deriv.exists_bound_of_continuous hc
  have hf : Measurable F :=
    ((start_measurable H.measurable).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (hc.measurable.comp (measurable_const.sub measurable_snd))
  have hi (x : ℝ) : Integrable (fun z => F (x,z)) := by
    have hh := (hl 0 t le_rfl ht.1 ht.2 x).1
    exact hh.mul_bdd (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z => hC (y-z))
  have hu : Integrable F (m.prod volume) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
    refine (integrable_const C).mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hh := hl 0 t le_rfl ht.1 ht.2 x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hh' : Integrable (fun z => start a x (t,z)) := hh.1
    refine (integral_mono_ae (hi x).norm (hh'.mul_const C) (ae_of_all _ fun z => ?_)).trans_eq ?_
    · change ‖start a x (t,z)*k (y-z)‖ ≤ start a x (t,z)*C
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ start a x (t,z) from (hh.2.2 z).le)]
      exact mul_le_mul_of_nonneg_left (hC _) (hh.2.2 _).le
    rw [integral_mul_const,show (∫ z, start a x (t,z)) = 1 from hh.2.1,one_mul]
  have h := (H.score_density hQ).signedParametrixMixture H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip
  change _ = ∫ x, ∫ z, F (x,z) ∂volume ∂m
  rw [← integral_prod F hu,integral_prod_symm F hu]
  simp only [slope,averageLaw,scalarMeasureConvolution,mul_one,← (h _ ht).2.2.2]
  erw [integral_withDensity_ofReal _ _
    ((scalarParametrixInitialMixture_measurable a H.measurable (Q 0)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable (h _ ht).2.1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact (integral_mul_const (μ := m) (k (y-z)) (fun x => start a x (t,z))).symm

theorem score_mixture (H : Elliptic a T) (hQ : PriceEquation a T Q)
    (hp : 1 < p) (ht : t ∈ Ioc 0 T) (hδ : 0 < δ) (y : ℝ) :
    scoreCost p (scalarParametrixInitialMixture a (Q 0)) (slope Q δ) (t,y) ≤
      ∫⁻ x, scoreCost p (start a x) (kernelGrad a δ x) (t,y) ∂(Q 0 : Measure ℝ) := by
  have hk := H.kernel (ht.1.le.trans ht.2)
  have h := (H.score_density hQ).signedParametrixMixture H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip
  have hpos := (hk.initialMixture H.measurable Q h).2.1 t ht y
  obtain ⟨hm,_,hl,_,_,_,B,V,_,_,hB,hV,hu,_⟩ := hk
  unfold scoreCost
  rw [mixed_slope H hQ ht hδ y]
  exact mixture_holder (q := fun x => start a x (t,y)) (g := fun x => kernelGrad a δ x (t,y))
    hp ((start_measurable H.measurable).comp (measurable_id.prodMk measurable_const))
      (fun x => (hl 0 t le_rfl ht.1 ht.2 x).2.2 y)
      (gaussianBoundedKernel_probability_integrable _ hm T V B hV hB hu (Q 0)
        0 t y le_rfl ht.1 ht.2) hpos
      ((grad_measurable H.measurable δ).comp (measurable_id.prodMk measurable_const))

def momentCost (a : Field) (Q : ℝ → ProbabilityMeasure ℝ) (p δ t : ℝ) :=
  ∫⁻ y : ℝ, scoreCost p (scalarParametrixInitialMixture a (Q 0)) (slope Q δ) (t,y)

theorem measurable_momentCost (ha : Measurable a) (hQ : Continuous Q) (p δ : ℝ) :
    Measurable (momentCost a Q p δ) :=
  (measurable_scoreCost (scalarParametrixInitialMixture_measurable a ha (Q 0))
    (scalarMeasureConvolution_joint_measurable Q hQ _
      (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2.continuous.measurable
      (fun _ => 1) measurable_const)).lintegral_prod_right'

theorem Elliptic.uniform_mixed_score (A : Elliptic a T) (hT : 0 < T) (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : Field} (H : Elliptic a T), A.SameBounds H →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation a T Q →
      ∀ τ > 0, 2*τ ≤ T → ∃ e : ℝ, 0 < e ∧ ∀ δ ∈ Ioc (0:ℝ) e,
      (∫⁻ t in Ioc τ (2*τ), momentCost a Q p δ t) ≤ ENNReal.ofReal (K*τ^(1-p/2)) := by
  obtain ⟨K,hK,h⟩ := A.uniform_dirac_score hT hp
  refine ⟨K,hK,?_⟩
  intro a H heq Q hQ τ hτ ht
  let R := √τ
  have hr : 0 < R := sqrt_pos.mpr hτ
  have hsq : R^2 = τ := sq_sqrt hτ.le
  have hk : R^2/R^p = τ^(1-p/2) := by
    rw [hsq,Real.rpow_sub hτ,Real.rpow_one]
    unfold R
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hτ.le,one_div,inv_mul_eq_div]
  obtain ⟨e,he,h'⟩ := h H heq R hr (by rwa [hsq])
  refine ⟨e,he,?_⟩
  intro δ hδ
  let S := band R ×ˢ (univ : Set ℝ)
  let F := scoreCost p (scalarParametrixInitialMixture a (Q 0)) (slope Q δ)
  let G (w : Pt) (x : ℝ) := scoreCost p (start a x) (kernelGrad a δ x) w
  have hm : Measurable F := measurable_scoreCost
    (scalarParametrixInitialMixture_measurable a H.measurable (Q 0))
    (plain_continuous hQ.1 (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2
      (bump_compact hδ.1).deriv).measurable
  have hg : Measurable (Function.uncurry G) := by
    have hu := (start_measurable H.measurable).comp measurable_swap
    have hd := (grad_measurable H.measurable δ).comp measurable_swap
    exact (((continuous_abs.measurable.comp hd).pow_const p).div
      (hu.pow_const (p-1))).ennreal_ofReal
  have heq : (∫⁻ w in S, F w) = ∫⁻ t in Ioc τ (2*τ), momentCost a Q p δ t := by
    unfold S band
    erw [setLIntegral_prod F hm.aemeasurable]
    rw [hsq,Measure.restrict_univ,Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rfl
  rw [← heq,← hk]
  have hw : (∫⁻ w in S, F w) ≤ ∫⁻ w in S, ∫⁻ x, G w x ∂(Q 0 : Measure ℝ) := by
    refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono ?_)
    rintro ⟨t,y⟩ hw
    have htt : t ∈ Ioc 0 T := ⟨(sq_pos_of_pos hr).trans_le hw.1.1,
      hw.1.2.trans (by rwa [hsq])⟩
    exact score_mixture H hQ hp htt hδ.1 y
  rw [lintegral_lintegral_swap (f := G) hg.aemeasurable] at hw
  refine hw.trans ((lintegral_mono (μ := (Q 0 : Measure ℝ)) (h' δ hδ)).trans_eq ?_)
  rw [lintegral_const,measure_univ,mul_one]

theorem Elliptic.mixed_score (H : Elliptic a T) (hT : 0 < T) (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation a T Q →
      ∀ τ > 0, 2*τ ≤ T → ∃ e : ℝ, 0 < e ∧ ∀ δ ∈ Ioc (0:ℝ) e,
      (∫⁻ t in Ioc τ (2*τ), momentCost a Q p δ t) ≤ ENNReal.ofReal (K*τ^(1-p/2)) := by
  obtain ⟨K,hK,h⟩ := H.uniform_mixed_score hT hp
  exact ⟨K,hK,h H H.same⟩

end
end LSV.Calibration.V5
