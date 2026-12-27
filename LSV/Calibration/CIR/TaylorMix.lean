/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorProbe
import LSV.Calibration.V5.MixtureScore

/-!
# Mixtures of the tested price flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

variable (H : Elliptic f T) {e : ℝ}

open V5 (start Transitions band slab slab_inner slab_time rate scoreCost measurable_scoreCost bell tail_exponent start_measurable)


open V5 (mixture_holder)
theorem mixed (hQ : PriceEquation f T Q) (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k)
    (ht : t ∈ Ioc 0 T) (c y : ℝ) :
    flux Q H.coeff k c (t,y) = ∫ x, sample H k c x (t,y) ∂(Q 0 : Measure ℝ) := by
  obtain ⟨hm,_,hl,_,_,_,_,_,_,_,_,_⟩ := H.kernel (ht.1.le.trans ht.2)
  let m := (Q 0 : Measure ℝ)
  let l := test H.coeff k c (t,y)
  let F (z : ℝ × ℝ) := start f z.1 (t,z.2) * l z.2
  have hm' : Measurable l := (test_meas H hc c).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C,hC⟩ := test_bound H hc hk c (t,y)
  have hf : Measurable F :=
    ((start_measurable H.measurable).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (hm'.comp measurable_snd)
  have hi (x : ℝ) : Integrable (fun z => F (x,z)) := by
    have hh := (hl 0 t le_rfl ht.1 ht.2 x).1
    exact hh.mul_bdd hm'.aestronglyMeasurable (ae_of_all _ hC)
  have hu : Integrable F (m.prod volume) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
    refine (integrable_const C).mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hh := hl 0 t le_rfl ht.1 ht.2 x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hh' : Integrable (fun z => start f x (t,z)) := hh.1
    refine (integral_mono_ae (hi x).norm (hh'.mul_const C) (ae_of_all _ fun z => ?_)).trans_eq ?_
    · change ‖start f x (t,z)*l z‖ ≤ start f x (t,z)*C
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ start f x (t,z) from (hh.2.2 z).le)]
      exact mul_le_mul_of_nonneg_left (hC _) (hh.2.2 _).le
    rw [integral_mul_const,show (∫ z, start f x (t,z)) = 1 from hh.2.1,one_mul]
  have h := (H.score_density hQ).signedParametrixMixture H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip
  change _ = ∫ x, ∫ z, F (x,z) ∂volume ∂m
  rw [← integral_prod F hu,integral_prod_symm F hu]
  rw [flux_eq H Q hc hk]
  simp only [← (h _ ht).2.2.2]
  erw [integral_withDensity_ofReal _ _
    ((scalarParametrixInitialMixture_measurable f H.measurable (Q 0)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable (h _ ht).2.1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact (integral_mul_const (μ := m) (l z) (fun x => start f x (t,z))).symm

theorem mixture (hQ : PriceEquation f T Q) (hc : ContDiff ℝ ∞ k) (hk₀ : HasCompactSupport k)
    (hp : 1 < p) (ht : t ∈ Ioc 0 T) (c y : ℝ) :
    scoreCost p (scalarParametrixInitialMixture f (Q 0)) (flux Q H.coeff k c) (t,y) ≤
      ∫⁻ x, scoreCost p (start f x) (sample H k c x) (t,y) ∂(Q 0 : Measure ℝ) := by
  have hk := H.kernel (ht.1.le.trans ht.2)
  have h := (H.score_density hQ).signedParametrixMixture H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip
  have hpos := (hk.initialMixture H.measurable Q h).2.1 t ht y
  obtain ⟨hm,_,hl,_,_,_,B,V,_,_,hB,hV,hu,_⟩ := hk
  unfold scoreCost
  rw [mixed H hQ hc hk₀ ht c y]
  exact mixture_holder (q := fun x => start f x (t,y)) (g := fun x => sample H k c x (t,y))
    hp ((start_measurable H.measurable).comp (measurable_id.prodMk measurable_const))
      (fun x => (hl 0 t le_rfl ht.1 ht.2 x).2.2 y)
      (gaussianBoundedKernel_probability_integrable _ hm T V B hV hB hu (Q 0)
        0 t y le_rfl ht.1 ht.2) hpos
      ((sample_meas H hc c).comp (measurable_id.prodMk measurable_const))


end Morrey

end
end LSV.Calibration.CIR
