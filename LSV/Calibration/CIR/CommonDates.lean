/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakDates

/-!
# A common Lipschitz representative on the time-price plane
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


include H in
theorem common_dates (hc : Temporal d.T d.a) :
    ∃ (L : ℝ≥0) (f : Field), LipschitzWith L f ∧
    ∀ᵐ t ∂times d.T, ∀ x, f (t,x) = d.a (t,x) := by
  obtain ⟨K,hk,hl⟩ := hc
  let S := {x | ∃ g, DateLine d.T d.a K x g}
  have hs : ∀ᵐ x ∂volume, x ∈ S := by
    filter_upwards [hl] with x hx
    obtain ⟨_,hv,hb⟩ := hx
    exact date_line hv hb
  let u (x : ℝ) := Classical.epsilon (DateLine d.T d.a K x)
  have he {x : ℝ} (hx : x ∈ S) : DateLine d.T d.a K x (u x) := Classical.epsilon_spec hx
  let L : ℝ≥0 := ⟨K+|H.K|,by positivity⟩
  let v : Field := fun z => u z.2 z.1
  have hv : LipschitzOnWith L v (Ioo 0 d.T ×ˢ S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨s,y⟩ ⟨hs,hy⟩
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    change |u x t-u y s| ≤ (K+|H.K|)*max |t-s| |x-y|
    rw [add_mul]
    refine (abs_sub_le (u x t) (u x s) (u y s)).trans (add_le_add
      (((he hx).lip t ht s hs).trans (mul_le_mul_of_nonneg_left (le_max_left ..) hk)) ?_)
    exact (DateLine.same_time H hk (he hx) (he hy) hs).trans
      (mul_le_mul (le_abs_self _) (le_max_right ..) (abs_nonneg _) (abs_nonneg _))
  obtain ⟨g,hg,hv⟩ := hv.extend_real
  refine ⟨L,g,hg,?_⟩
  have hu : ∀ᵐ t ∂volume.restrict (Ioo 0 d.T), ∀ᵐ x ∂volume, g (t,x) = d.a (t,x) := by
    apply (Measure.ae_ae_comm (p := fun t x => g (t,x) = d.a (t,x))
      (measurableSet_eq_fun hg.continuous.measurable d.ma)).mpr
    filter_upwards [hs] with x hx
    filter_upwards [(he hx).agree,ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact (hv (show (t,x) ∈ Ioo 0 d.T ×ˢ S from ⟨ht',hx⟩)).symm.trans ht
  rw [times,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [hu,ae_restrict_mem measurableSet_Ioo] with t ht hm
  exact congrFun (Measure.eq_of_ae_eq (show (fun x => g (t,x)) =ᵐ[volume] fun x => d.a (t,x) from ht)
    (hg.continuous.comp (continuous_const.prodMk continuous_id))
    (H.lipschitz _ (Ioo_subset_Icc_self hm)).continuous)

end Fisher

end
end LSV.Calibration.CIR
