/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.PriceSmoothing
import LSV.SpaceTimeInverseRootChain

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace LSV.FluxEstimates

noncomputable section

private abbrev E := ℝ × (ℝ × ℝ)
private abbrev plane : Measure (ℝ × ℝ) := volume.prod volume
private abbrev joint : Measure E := volume.prod plane
private abbrev window (J : Set ℝ) : Measure E := (volume.restrict J).prod plane

private def timeSlice (ψ : LSV.smoothCompactSpaceTimeTests) (t : ℝ) :
    LSV.smoothCompactTests :=
  ⟨fun z => ψ (t,z), ψ.property.1.comp (contDiff_const.prodMk contDiff_id), by
    apply HasCompactSupport.intro (ψ.property.2.image continuous_snd)
    intro z hz
    exact Function.notMem_support.mp (fun h => hz ⟨(t,z),subset_closure h,rfl⟩)⟩

private theorem timeSlice_derivative (ψ : LSV.smoothCompactSpaceTimeTests) (t : ℝ)
    (z : ℝ × ℝ) :
    LSV.smoothTestDerivative (1,0) (timeSlice ψ t) z =
      LSV.spaceTimeTestSpatialDerivative (1,0) ψ (t,z) := by
  change fderiv ℝ (fun u : ℝ × ℝ => ψ (t,u)) z (1,0) = _
  simpa only [sub_zero] using LSV.spaceTimeTest_slice_translate_derivative ψ t z 0 (1,0)

private theorem test_on_window (J : Set ℝ) (ψ : LSV.smoothCompactSpaceTimeTests)
    (hψ : tsupport (ψ : E → ℝ) ⊆ J ×ˢ (univ : Set (ℝ × ℝ))) (f D : E → ℝ) :
    (∫ w, D w * ψ w ∂window J) = (∫ w, D w * ψ w ∂joint) ∧
    (∫ w, f w * LSV.spaceTimeTestSpatialDerivative (1,0) ψ w ∂window J) =
      ∫ w, f w * LSV.spaceTimeTestSpatialDerivative (1,0) ψ w ∂joint := by
  have hμ : window J = joint.restrict (J ×ˢ (univ : Set (ℝ × ℝ))) :=
    Measure.restrict_prod_eq_prod_univ J
  rw [hμ]
  constructor <;> apply setIntegral_eq_integral_of_forall_compl_eq_zero
  · intro w hw
    rw [image_eq_zero_of_notMem_tsupport (fun hin => hw (hψ hin)), mul_zero]
  · intro w hw
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hin => hw (hψ hin))
    change f w * fderiv ℝ (ψ : E → ℝ) w (0,(1,0)) = 0
    rw [hzero, zero_apply, mul_zero]

private theorem from_window_tests (J : Set ℝ) (f D : E → ℝ)
    (hf : Integrable f (window J)) (hD : Integrable D (window J))
    (h : ∀ ψ : LSV.smoothCompactSpaceTimeTests,
      (∫ w, D w * ψ w ∂window J) =
      -(∫ w, f w * LSV.spaceTimeTestSpatialDerivative (1,0) ψ w ∂window J)) :
    HasWindowWeakPriceDerivative J f D := by
  have hμ : window J = joint.restrict (J ×ˢ (univ : Set (ℝ × ℝ))) :=
    Measure.restrict_prod_eq_prod_univ J
  refine ⟨?_, ?_, ?_⟩
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hμ ▸ hf).locallyIntegrable
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hμ ▸ hD).locallyIntegrable
  · intro ψ hs
    obtain ⟨hleft,hright⟩ := test_on_window J ψ hs f D
    simpa only [hleft,hright] using h ψ

private theorem window_test_integrable {μ : Measure E} (g : E → ℝ) (hg : Integrable g μ)
    (ψ : LSV.smoothCompactSpaceTimeTests) :
    Integrable (fun w => g w * ψ w) μ ∧
    Integrable (fun w => g w * LSV.spaceTimeTestSpatialDerivative (1,0) ψ w) μ := by
  obtain ⟨C,hC⟩ := ψ.property.2.exists_bound_of_continuous ψ.property.1.continuous
  have hs := LSV.spaceTimeTestSpatialDerivative_smooth (1,0) ψ
  obtain ⟨C',hC'⟩ := (LSV.spaceTimeTestSpatialDerivative_compact (1,0) ψ).exists_bound_of_continuous
    hs.continuous
  exact ⟨hg.mul_bdd ψ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hC),
    hg.mul_bdd hs.continuous.aestronglyMeasurable (ae_of_all _ hC')⟩

/-- Assemble timewise spatial weak identities into the joint one. -/
theorem weak_priceDerivative_of_planar (J : Set ℝ) (f D : E → ℝ)
    (hf : Integrable f (window J)) (hD : Integrable D (window J))
    (h : ∀ᵐ t ∂volume.restrict J, LSV.HasWeakDirectionalDerivative
      (fun z => f (t,z)) (fun z => D (t,z)) (1,0)) :
    HasWindowWeakPriceDerivative J f D := by
  apply from_window_tests J f D hf hD
  intro ψ
  rw [integral_prod _ (window_test_integrable D hD ψ).1,
      integral_prod _ (window_test_integrable f hf ψ).2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  have hh := ht.2.2 (timeSlice ψ t)
  rw [Measure.volume_eq_prod] at hh
  simp only [timeSlice_derivative] at hh
  exact hh

/-- Assemble the weak identities on the price fibres. -/
theorem weak_priceDerivative_of_fibres (J : Set ℝ) (f D : E → ℝ)
    (hf : Integrable f (window J)) (hD : Integrable D (window J))
    (h : ∀ᵐ b ∂(volume.restrict J).prod volume, LSV.HasWeakScalarDerivative
      (fun x => f (b.1,(x,b.2))) (fun x => D (b.1,(x,b.2)))) :
    HasWindowWeakPriceDerivative J f D := by
  apply from_window_tests J f D hf hD
  intro ψ
  let e := priceFibreCoordinates.toHomeomorph.toMeasurableEquiv
  have m : MeasurePreserving e (((volume.restrict J).prod volume).prod volume) (window J) :=
    priceFibreCoordinates_preserving (volume.restrict J)
  let left := fun w : E => D w * ψ w
  let right := fun w : E => f w * LSV.spaceTimeTestSpatialDerivative (1,0) ψ w
  have hL := m.integrable_comp_of_integrable (window_test_integrable D hD ψ).1
  have hR := m.integrable_comp_of_integrable (window_test_integrable f hf ψ).2
  change (∫ w, left w ∂window J) = -(∫ w, right w ∂window J)
  rw [← m.integral_comp' left, ← m.integral_comp' right]
  change (∫ x, (left ∘ e) x ∂_) = -(∫ x, (right ∘ e) x ∂_)
  have hL' : Integrable (left ∘ e) (((volume.restrict J).prod volume).prod volume) := hL
  have hR' : Integrable (right ∘ e) (((volume.restrict J).prod volume).prod volume) := hR
  rw [integral_prod _ hL', integral_prod _ hR', ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with b hb
  have hh := hb.2.2 (LSV.scalarTestSection (timeSlice ψ b.1) b.2)
  simp only [LSV.scalarTestSection_derivative, timeSlice_derivative] at hh
  exact hh

/-- The factor-only variance commutes with the weak price derivative. -/
theorem weak_priceDerivative_mul_factor (J : Set ℝ) (hJ : IsOpen J)
    (p D : E → ℝ) (v : ℝ × ℝ → ℝ)
    (hp : Integrable p (window J)) (hD : Integrable D (window J))
    (hw : HasWindowWeakPriceDerivative J p D)
    (hvp : Integrable (fun u : E => v (u.1,u.2.2) * p u) (window J))
    (hvD : Integrable (fun u : E => v (u.1,u.2.2) * D u) (window J)) :
    HasWindowWeakPriceDerivative J (fun u => v (u.1,u.2.2) * p u)
      (fun u => v (u.1,u.2.2) * D u) := by
  let m := priceFibreCoordinates_preserving (volume.restrict J)
  have hpF := (m.integrable_comp_of_integrable hp).prod_right_ae
  have hDF := (m.integrable_comp_of_integrable hD).prod_right_ae
  apply weak_priceDerivative_of_fibres J _ _ hvp hvD
  filter_upwards [hpF, hDF, weak_priceDerivative_fibres J hJ p D hw hpF hDF] with b hp' hD' hb
  exact scalar_weak_const_mul _ _ (v b) hp' hD' hb

private theorem integrable_variance_mul_density {μ : Measure E} (p V : E → ℝ)
    (hp : Integrable p μ) (hpm : Measurable p) (hVm : Measurable V) (hp0 : ∀ u, 0 ≤ p u)
    (hV0 : ∀ u, 0 ≤ V u) (s : ℝ) (hs : 1 ≤ s)
    (hB : Integrable (fun u => V u ^ s * p u) μ) :
    Integrable (fun u => V u * p u) μ := by
  apply (hp.add hB).mono' (hVm.mul hpm).aestronglyMeasurable
  apply ae_of_all
  intro u
  change ‖V u * p u‖ ≤ p u + V u ^ s * p u
  rw [Real.norm_of_nonneg (mul_nonneg (hV0 u) (hp0 u))]
  by_cases hv : V u ≤ 1
  · have hh := mul_le_mul_of_nonneg_right hv (hp0 u)
    have h2 := mul_nonneg (Real.rpow_nonneg (hV0 u) s) (hp0 u)
    linarith
  · have hh := mul_le_mul_of_nonneg_right
      (show V u ≤ V u ^ s by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hv) hs) (hp0 u)
    linarith [hp0 u]

/-- The moment of order r/(r-1) under p is the only positive variance
moment needed for the weighted price derivative. -/
theorem integrable_variance_mul_root_gradient {μ : Measure E} (p V G : E → ℝ)
    (hpm : Measurable p) (hVm : Measurable V) (hp0 : ∀ u, 0 ≤ p u)
    (hV0 : ∀ u, 0 ≤ V u) (r : ℝ) (hr : 1 < r)
    (hB : Integrable (fun u => V u ^ Real.conjExponent r * p u) μ)
    (hG : MemLp G (ENNReal.ofReal r) μ) :
    Integrable (fun u => V u * (r * (p u ^ (1/r)) ^ (r-1) * G u)) μ := by
  let s := Real.conjExponent r
  let f := fun u => V u * (p u ^ (1/r)) ^ (r-1)
  have hrs := Real.HolderConjugate.conjExponent hr
  have hfm : Measurable f := hVm.mul ((hpm.pow_const _).pow_const _)
  have hf : MemLp f (ENNReal.ofReal s) μ := by
    apply LSV.memLp_of_integrable_abs_rpow _ _ hrs.symm.pos hfm.aestronglyMeasurable
    apply hB.congr
    apply ae_of_all
    intro u
    dsimp only [f,s]
    have hu := Real.rpow_nonneg (hp0 u) (1/r)
    rw [abs_of_nonneg (mul_nonneg (hV0 u) (Real.rpow_nonneg hu (r-1))),
        Real.mul_rpow (hV0 u) (Real.rpow_nonneg hu (r-1)), ← Real.rpow_mul hu,
        hrs.sub_one_mul_conj, ← Real.rpow_mul (hp0 u),
        one_div_mul_cancel (by linarith : r ≠ 0), Real.rpow_one]
  letI : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal r) :=
    hrs.symm.ennrealOfReal
  have hi : Integrable (fun u => f u * G u) μ := memLp_one_iff_integrable.mp (hf.fun_mul hG)
  apply (hi.const_mul r).congr
  exact ae_of_all _ (fun u => by dsimp only [f]; ring)

/-- Hypotheses of the convolution proposition from an actual weak root
gradient and the indicated positive variance moment. -/
theorem smoothing_derivatives_of_root (δ T : ℝ) (p G : E → ℝ) (v : ℝ × ℝ → ℝ)
    (hpm : Measurable p) (hp0 : ∀ u, 0 ≤ p u) (hvm : Measurable v) (hv0 : ∀ b, 0 < v b)
    (r : ℝ) (hr : 1 < r)
    (hp : Integrable p (window (Ioo δ T)))
    (hroot : MemLp (fun u => p u ^ (1/r)) (ENNReal.ofReal r) (window (Ioo δ T)))
    (hG : MemLp G (ENNReal.ofReal r) (window (Ioo δ T)))
    (hweak : ∀ᵐ t ∂volume.restrict (Ioo δ T), LSV.HasWeakDirectionalDerivative
      (fun z => p (t,z) ^ (1/r)) (fun z => G (t,z)) (1,0))
    (hB : Integrable (fun u : E => v (u.1,u.2.2) ^ Real.conjExponent r * p u)
      (window (Ioo δ T))) :
    let V := fun u : E => v (u.1,u.2.2)
    let D := fun u => r * (p u ^ (1/r)) ^ (r-1) * G u
    Integrable D (window (Ioo δ T)) ∧
    Integrable (fun u => V u * D u) (window (Ioo δ T)) ∧
    HasWindowWeakPriceDerivative (Ioo δ T) p D ∧
    HasWindowWeakPriceDerivative (Ioo δ T) (fun u => V u * p u) (fun u => V u * D u) := by
  let J := Ioo δ T
  let V := fun u : E => v (u.1,u.2.2)
  let D := fun u => r * (p u ^ (1/r)) ^ (r-1) * G u
  have hVm : Measurable V := hvm.comp (measurable_fst.prodMk measurable_snd.snd)
  have hp' : Integrable p ((volume.restrict J).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod]
  have hr' : MemLp (fun u => p u ^ (1/r)) (ENNReal.ofReal r)
      ((volume.restrict J).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod]
  have hG' : MemLp G (ENNReal.ofReal r)
      ((volume.restrict J).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod]
  obtain ⟨hD, hDw, _⟩ := LSV.spaceTime_inverse_root_chain (volume.restrict J)
    p G r hr hp' (ae_of_all _ hp0) hr' hG' (1,0) hweak
  rw [Measure.volume_eq_prod] at hD
  have hD' := weak_priceDerivative_of_planar J p D hp hD (hDw.mono fun _ ht => ht.2.2)
  have hV0 (u : E) : 0 ≤ V u := (hv0 _).le
  have hvp := integrable_variance_mul_density p V hp hpm hVm hp0 hV0 _
    (Real.HolderConjugate.conjExponent hr).symm.lt.le hB
  have hvD := integrable_variance_mul_root_gradient p V G hpm hVm hp0 hV0 r hr hB hG
  exact ⟨hD,hvD,hD',weak_priceDerivative_mul_factor J isOpen_Ioo p D v hp hD hD' hvp hvD⟩

end

end LSV.FluxEstimates
