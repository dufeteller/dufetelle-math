/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TimeScore

/-!
# Weak time derivative of scalar price tests under the price equation
-/

open MeasureTheory Set Real Filter
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (H : V5.Target d)
  (q : PriceDensity d.T Q) {B : ℝ × ℝ → ℝ}

theorem weak_primitive {F G : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hi : IntegrableOn G (Icc 0 T))
    (he : ∀ s ∈ Icc 0 T, F s = F 0 + ∫ r in 0..s, G r)
    (θ : ℝ → ℝ) (hc : ContDiff ℝ ∞ θ) (hk : tsupport θ ⊆ Ioo 0 T) :
    (∫ s, G s*θ s) = -(∫ s, F s*deriv θ s) := by
  have ha := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hi
  have h₀ : (0:ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hs : AbsolutelyContinuousOnInterval F 0 T := by
    have hh : AbsolutelyContinuousOnInterval (fun _ => F 0) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    apply (hh.add (ha.absolutelyContinuousOnInterval_intervalIntegral h₀)).congr
    rw [uIcc_of_le hT.le]
    exact fun s h => (he s h).symm
  have hd : deriv F =ᵐ[volume.restrict (Ioc 0 T)] G := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha.ae_hasDerivAt_integral]
      with s hst h
    have hu : s ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hst
    apply HasDerivAt.deriv
    refine ((h hu _ h₀).const_add (F 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hst.1 hst.2] with z hz
    exact he _ hz
  have ht := hs.integral_mul_deriv_eq_deriv_mul
    (hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hθ : ∀ x ∉ Ioo 0 T, θ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hk h))
  rw [hθ T (by simp),hθ 0 (by simp),mul_zero,mul_zero,sub_self,zero_sub,
    intervalIntegral.integral_of_le hT.le,intervalIntegral.integral_of_le hT.le] at ht
  have hl : (∫ x in Ioc 0 T, deriv F x * θ x) = ∫ x, G x * θ x := by
    refine Eq.trans (b := ∫ x in Ioc 0 T, G x * θ x) (integral_congr_ae (hd.mono fun x hx => congrArg (· * θ x) hx)) ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (hθ x (fun h => hx (Ioo_subset_Ioc_self h)))
  have hr : (∫ x in Ioc 0 T, F x * deriv θ x) = ∫ x, F x * deriv θ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (Function.notMem_support.mp fun h =>
        hx (Ioo_subset_Ioc_self (hk (support_deriv_subset h))))
  rw [hl,hr] at ht
  linarith

def delta (φ : scalarCompactTests) (x : ℝ) := deriv (deriv φ.val) x - deriv φ.val x

theorem delta_regular (φ : scalarCompactTests) :
    Continuous (delta φ) ∧ HasCompactSupport (delta φ) := by
  obtain ⟨hs,hk⟩ := φ.property
  have h₁ := (contDiff_infty_iff_deriv.mp hs).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact ⟨h₂.continuous.sub h₁.continuous,hk.deriv.deriv.sub hk.deriv⟩

include H in
theorem delta_integrable (hQ : V5.PriceEquation d.a d.T Q) (φ : scalarCompactTests) :
    IntegrableOn (d.priceAverage Q (delta φ)) (Icc 0 d.T) := by
  obtain ⟨hc,hk⟩ := delta_regular φ
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  exact H.priceAverage_integrable hQ.1 (g := fun w => delta φ w.2)
    (hc.measurable.comp measurable_snd) le_rfl (fun _ _ => hC)

theorem tested_integrable {U : Set ℝ} {f θ : ℝ → ℝ} (hi : LocallyIntegrableOn f U)
    (hc : Continuous θ) (hk : HasCompactSupport θ) (hs : tsupport θ ⊆ U) :
    Integrable (fun x => θ x * f x) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport θ) ?_).mp
    ((hi.integrableOn_compact_subset hs hk).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hC))
  intro x hx
  by_contra hn
  exact hx (mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _)

include H in
theorem TimeScore.pair_eq (hQ : V5.PriceEquation d.a d.T Q) (h : TimeScore d.T Q B)
    (φ : scalarCompactTests) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), pair Q B φ s = d.priceAverage Q (delta φ) s := by
  let F := pair Q B φ
  let G := d.priceAverage Q (delta φ)
  have hi : LocallyIntegrableOn F (Ioo 0 d.T) := h.local_pair hQ.1 φ
  have hj : IntegrableOn G (Icc 0 d.T) := delta_integrable H hQ φ
  have hk := (hj.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  have he : ∀ᵐ s ∂volume, s ∈ Ioo 0 d.T → (F-G) s = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.sub hk)
    intro θ hc ht hs
    have hh := weak_primitive (F := priceTest Q φ) d.T_pos hj
      (hQ.2 φ.val φ.property.1 φ.property.2) θ hc hs
    simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
    rw [integral_sub (tested_integrable hi hc.continuous ht hs)
      (tested_integrable hk hc.continuous ht hs)]
    simp_rw [mul_comm (θ _)]
    exact sub_eq_zero.mpr ((h.weak φ θ hc ht hs).trans hh.symm)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioo] with s hst hs
  exact sub_eq_zero.mp (hst hs)

end Score
end
end LSV.Calibration.CIR
