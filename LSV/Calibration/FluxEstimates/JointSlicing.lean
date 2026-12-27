/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.ScalarSlicing
import LSV.LastCoordinateMarginal
import LSV.WeakSpaceTimeDerivativeSlicing

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace LSV.FluxEstimates

noncomputable section

private abbrev Base := ℝ × ℝ
private abbrev Joint := Base × ℝ
private abbrev baseMeasure : Measure Base := volume.prod volume
private abbrev jointMeasure : Measure Joint := baseMeasure.prod volume

/-- Pair a locally integrable field with a compact one-dimensional test,
on a compact subset of the parameter domain. -/
private theorem compact_fibre_pairing (U : Set Base) (f : Joint → ℝ)
    (hf : LocallyIntegrableOn f (U ×ˢ (univ : Set ℝ)) jointMeasure)
    (g : ℝ → ℝ) (hg : Continuous g) (hgK : HasCompactSupport g)
    (K : Set Base) (hKU : K ⊆ U) (hK : IsCompact K) :
    Integrable (fun w : Joint => f w * g w.2) ((baseMeasure.restrict K).prod volume) := by
  obtain ⟨C, hC⟩ := hgK.exists_bound_of_continuous hg
  have hlocal := hf.integrableOn_compact_subset
    (show K ×ˢ tsupport g ⊆ U ×ˢ (univ : Set ℝ) from fun w hw => ⟨hKU hw.1, trivial⟩)
    (hK.prod hgK)
  have hsmall : IntegrableOn (fun w : Joint => f w * g w.2) (K ×ˢ tsupport g) jointMeasure :=
    hlocal.mul_bdd (hg.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => hC w.2)
  have hs : IntegrableOn (fun w : Joint => f w * g w.2) (univ ×ˢ tsupport g)
      ((baseMeasure.restrict K).prod volume) := by
    change Integrable _ (((baseMeasure.restrict K).prod volume).restrict (univ ×ˢ tsupport g))
    rwa [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
  apply (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ tsupport g) ?_).mp hs
  intro w hw
  refine ⟨trivial, ?_⟩
  by_contra hn
  exact hw (by simp [image_eq_zero_of_notMem_tsupport hn])

private theorem locallyIntegrableOn_fibre_pairing (U : Set Base) (hU : IsOpen U)
    (f : Joint → ℝ) (hf : LocallyIntegrableOn f (U ×ˢ (univ : Set ℝ)) jointMeasure)
    (g : ℝ → ℝ) (hg : Continuous g) (hgK : HasCompactSupport g) :
    LocallyIntegrableOn (fun b : Base => ∫ x, f (b,x) * g x) U baseMeasure := by
  apply (locallyIntegrableOn_iff hU.isLocallyClosed).2
  intro K hKU hK
  exact (compact_fibre_pairing U f hf g hg hgK K hKU hK).integral_prod_left

/-- The signed tested field is integrable even when the underlying numerator
has infinite total mass. -/
private theorem tensor_pairing_integrable (U : Set Base) (f : Joint → ℝ)
    (hf : LocallyIntegrableOn f (U ×ˢ (univ : Set ℝ)) jointMeasure)
    (a : Base → ℝ) (ha : Continuous a) (haK : HasCompactSupport a)
    (haU : tsupport a ⊆ U)
    (g : ℝ → ℝ) (hg : Continuous g) (hgK : HasCompactSupport g) :
    Integrable (fun w : Joint => a w.1 * (f w * g w.2)) jointMeasure := by
  obtain ⟨C, hC⟩ := haK.exists_bound_of_continuous ha
  have hsmall := compact_fibre_pairing U f hf g hg hgK (tsupport a) haU haK
  have hh : Integrable (fun w : Joint => a w.1 * (f w * g w.2))
      ((baseMeasure.restrict (tsupport a)).prod volume) :=
    hsmall.bdd_mul (ha.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun w => hC w.1)
  rw [Measure.restrict_prod_eq_prod_univ] at hh
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport a ×ˢ (univ : Set ℝ)) ?_).mp hh
  intro w hw
  refine ⟨?_, trivial⟩
  by_contra hn
  exact hw (by simp [image_eq_zero_of_notMem_tsupport hn])

private theorem fixed_fibre_test_of_tensor (U : Set Base) (hU : IsOpen U)
    (f D : Joint → ℝ)
    (hf : LocallyIntegrableOn f (U ×ˢ (univ : Set ℝ)) jointMeasure)
    (hD : LocallyIntegrableOn D (U ×ˢ (univ : Set ℝ)) jointMeasure)
    (β : LSV.scalarCompactTests)
    (htensor : ∀ (a : Base → ℝ), ContDiff ℝ ∞ a → HasCompactSupport a →
      tsupport a ⊆ U →
      (∫ w : Joint, a w.1 * (D w * β w.2) ∂jointMeasure) =
        -(∫ w : Joint, a w.1 * (f w * deriv (β : ℝ → ℝ) w.2) ∂jointMeasure)) :
    ∀ᵐ b ∂baseMeasure.restrict U,
      (∫ x, D (b,x) * β x) = -(∫ x, f (b,x) * deriv (β : ℝ → ℝ) x) := by
  let L : Base → ℝ := fun b => ∫ x, D (b,x) * β x
  let R : Base → ℝ := fun b => ∫ x, f (b,x) * deriv (β : ℝ → ℝ) x
  have hb : Continuous (β : ℝ → ℝ) := β.property.1.continuous
  have hbd : Continuous (deriv (β : ℝ → ℝ)) := β.property.1.continuous_deriv (by simp)
  have hbdK : HasCompactSupport (deriv (β : ℝ → ℝ)) := β.property.2.deriv
  have hL : LocallyIntegrableOn L U baseMeasure :=
    locallyIntegrableOn_fibre_pairing U hU D hD β hb β.property.2
  have hR : LocallyIntegrableOn R U baseMeasure :=
    locallyIntegrableOn_fibre_pairing U hU f hf _ hbd hbdK
  have hzero : ∀ᵐ b ∂baseMeasure, b ∈ U → (L + R) b = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hL.add hR)
    intro a ha haK haU
    have hiL := tensor_pairing_integrable U D hD a ha.continuous haK haU β hb β.property.2
    have hiR := tensor_pairing_integrable U f hf a ha.continuous haK haU _ hbd hbdK
    have hIL : (∫ w : Joint, a w.1 * (D w * β w.2) ∂jointMeasure) =
        ∫ b, a b * L b ∂baseMeasure := by
      rw [integral_prod _ hiL]
      apply integral_congr_ae
      exact ae_of_all _ fun b => integral_const_mul (a b) (fun x : ℝ => D (b,x) * β x)
    have hIR : (∫ w : Joint, a w.1 * (f w * deriv (β : ℝ → ℝ) w.2) ∂jointMeasure) =
        ∫ b, a b * R b ∂baseMeasure := by
      rw [integral_prod _ hiR]
      apply integral_congr_ae
      exact ae_of_all _ fun b => integral_const_mul (a b)
        (fun x : ℝ => f (b,x) * deriv (β : ℝ → ℝ) x)
    have haL : Integrable (fun b => a b * L b) baseMeasure := by
      refine hiL.integral_prod_left.congr (ae_of_all _ fun b => ?_)
      exact integral_const_mul (a b) (fun x : ℝ => D (b,x) * β x)
    have haR : Integrable (fun b => a b * R b) baseMeasure := by
      refine hiR.integral_prod_left.congr (ae_of_all _ fun b => ?_)
      exact integral_const_mul (a b) (fun x : ℝ => f (b,x) * deriv (β : ℝ → ℝ) x)
    have h := htensor a ha haK haU
    rw [hIL, hIR] at h
    simp only [smul_eq_mul, Pi.add_apply, mul_add]
    rw [integral_add haL haR, h, neg_add_cancel]
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hzero] with b hb hbU
  have h := hb hbU
  change L b + R b = 0 at h
  exact eq_neg_of_add_eq_zero_left h

/-- Permute coordinates from `((t,y),x)` to `(t,(x,y))`. -/
def priceFibreCoordinates : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))

theorem priceFibreCoordinates_preserving (κ : Measure ℝ) [SFinite κ] :
    MeasurePreserving priceFibreCoordinates
      ((κ.prod volume).prod volume) (κ.prod (volume.prod volume)) :=
  LSV.lastCoordinate_reassociation κ volume volume

private abbrev Physical := ℝ × (ℝ × ℝ)
private abbrev physicalMeasure : Measure Physical := volume.prod (volume.prod volume)

/-- The weak price derivative in the open time window, tested jointly in
time, price and factor. Local integrability is understood inside the window. -/
def HasWindowWeakPriceDerivative (J : Set ℝ) (f D : Physical → ℝ) : Prop :=
  LocallyIntegrableOn f (J ×ˢ (univ : Set (ℝ × ℝ))) physicalMeasure ∧
  LocallyIntegrableOn D (J ×ˢ (univ : Set (ℝ × ℝ))) physicalMeasure ∧
  ∀ ψ : LSV.smoothCompactSpaceTimeTests,
    tsupport (ψ : Physical → ℝ) ⊆ J ×ˢ (univ : Set (ℝ × ℝ)) →
      (∫ w, D w * ψ w ∂physicalMeasure) =
        -(∫ w, f w * LSV.spaceTimeTestSpatialDerivative (1,0) ψ w ∂physicalMeasure)

private theorem localIntegrability_priceFibreCoordinates (J : Set ℝ) (hJ : IsOpen J)
    (f : Physical → ℝ)
    (hf : LocallyIntegrableOn f (J ×ˢ (univ : Set (ℝ × ℝ))) physicalMeasure) :
    LocallyIntegrableOn (f ∘ priceFibreCoordinates)
      ((J ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) jointMeasure := by
  apply (locallyIntegrableOn_iff ((hJ.prod isOpen_univ).prod isOpen_univ).isLocallyClosed).2
  intro K hK hKc
  have hsub : priceFibreCoordinates '' K ⊆ J ×ˢ (univ : Set (ℝ × ℝ)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hK hw).1.1, trivial⟩
  have hi := hf.integrableOn_compact_subset hsub (hKc.image priceFibreCoordinates.continuous)
  exact ((priceFibreCoordinates_preserving volume).integrableOn_image
    priceFibreCoordinates.toHomeomorph.measurableEmbedding).mp hi

private def physicalTensor (a : Base → ℝ) (β : LSV.scalarCompactTests) (w : Physical) : ℝ :=
  a (w.1,w.2.2) * β w.2.1

private theorem physicalTensor_tsupport (a : Base → ℝ) (β : LSV.scalarCompactTests)
    (haK : HasCompactSupport a) :
    tsupport (physicalTensor a β) ⊆
      priceFibreCoordinates '' (tsupport a ×ˢ tsupport (β : ℝ → ℝ)) := by
  apply closure_minimal _ ((haK.prod β.property.2).image priceFibreCoordinates.continuous).isClosed
  intro w hw
  change physicalTensor a β w ≠ 0 at hw
  refine ⟨priceFibreCoordinates.symm w, ⟨?_, ?_⟩, priceFibreCoordinates.apply_symm_apply w⟩
  · change (w.1,w.2.2) ∈ tsupport a
    apply subset_closure
    intro hz
    exact hw (by simp [physicalTensor, hz])
  · change w.2.1 ∈ tsupport (β : ℝ → ℝ)
    apply subset_closure
    intro hz
    exact hw (by simp [physicalTensor, hz])

private def physicalTensorTest (a : Base → ℝ) (ha : ContDiff ℝ ∞ a)
    (haK : HasCompactSupport a) (β : LSV.scalarCompactTests) : LSV.smoothCompactSpaceTimeTests :=
  ⟨physicalTensor a β, (ha.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
    (β.property.1.comp (contDiff_fst.comp contDiff_snd)),
    (haK.prod β.property.2).image priceFibreCoordinates.continuous |>.of_isClosed_subset
      isClosed_closure (physicalTensor_tsupport a β haK)⟩

private theorem physicalTensorTest_derivative (a : Base → ℝ) (ha : ContDiff ℝ ∞ a)
    (haK : HasCompactSupport a) (β : LSV.scalarCompactTests) (w : Physical) :
    LSV.spaceTimeTestSpatialDerivative (1,0) (physicalTensorTest a ha haK β) w =
      a (w.1,w.2.2) * deriv (β : ℝ → ℝ) w.2.1 := by
  let L : Physical →L[ℝ] Base :=
    (ContinuousLinearMap.fst ℝ Base ℝ).comp priceFibreCoordinates.symm.toContinuousLinearMap
  let R : Physical →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Base ℝ).comp priceFibreCoordinates.symm.toContinuousLinearMap
  have hA := (ha.differentiable (by simp) (L w)).hasFDerivAt.comp w L.hasFDerivAt
  have hB := (β.property.1.differentiable (by simp) (R w)).hasDerivAt.hasFDerivAt.comp w R.hasFDerivAt
  change fderiv ℝ ((a ∘ (L : Physical → Base)) * ((β : ℝ → ℝ) ∘ (R : Physical → ℝ))) w (0,(1,0)) = _
  rw [(hA.mul hB).fderiv]
  have hL : L (0,(1,0)) = 0 := rfl
  have hR : R (0,(1,0)) = 1 := rfl
  change a (L w) * (R (0,(1,0)) * deriv (β : ℝ → ℝ) (R w)) +
    β (R w) * (fderiv ℝ a (L w) (L (0,(1,0)))) = _
  rw [hL, hR, map_zero, mul_zero, add_zero, one_mul]
  rfl

/-- Joint weak derivatives give one common set of scalar weak fibres.
The weighted field may be locally integrable only in the open time window. -/
theorem weak_priceDerivative_fibres (J : Set ℝ) (hJ : IsOpen J)
    (f D : Physical → ℝ) (hw : HasWindowWeakPriceDerivative J f D)
    (hfsec : ∀ᵐ b ∂(volume.restrict J).prod volume, Integrable (fun x => f (b.1,(x,b.2))) volume)
    (hDsec : ∀ᵐ b ∂(volume.restrict J).prod volume, Integrable (fun x => D (b.1,(x,b.2))) volume) :
    ∀ᵐ b ∂(volume.restrict J).prod volume,
      LSV.HasWeakScalarDerivative (fun x => f (b.1,(x,b.2))) (fun x => D (b.1,(x,b.2))) := by
  apply scalar_test_common_ae_whole _ (f ∘ priceFibreCoordinates)
    (D ∘ priceFibreCoordinates) hfsec hDsec
  intro β
  let U : Set Base := J ×ˢ univ
  have hU : IsOpen U := hJ.prod isOpen_univ
  rw [Measure.restrict_prod_eq_prod_univ]
  apply fixed_fibre_test_of_tensor U hU _ _
    (localIntegrability_priceFibreCoordinates J hJ f hw.1)
    (localIntegrability_priceFibreCoordinates J hJ D hw.2.1) β
  intro a ha haK haU
  let ψ := physicalTensorTest a ha haK β
  have hψ : tsupport (ψ : Physical → ℝ) ⊆ J ×ˢ (univ : Set (ℝ × ℝ)) := by
    intro w hw'
    obtain ⟨u, hu, rfl⟩ := physicalTensor_tsupport a β haK hw'
    exact ⟨(haU hu.1).1, trivial⟩
  have h := hw.2.2 ψ hψ
  let m := priceFibreCoordinates_preserving volume
  rw [← m.integral_comp priceFibreCoordinates.toHomeomorph.measurableEmbedding,
      ← m.integral_comp priceFibreCoordinates.toHomeomorph.measurableEmbedding] at h
  have hl : (∫ w : Joint, D (priceFibreCoordinates w) * ψ (priceFibreCoordinates w)
      ∂jointMeasure) = ∫ w : Joint, a w.1 * (D (priceFibreCoordinates w) * β w.2)
      ∂jointMeasure := by
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      change D (priceFibreCoordinates w) * (a w.1 * β w.2) = _
      ring
  have hr : (∫ w : Joint, f (priceFibreCoordinates w) *
      LSV.spaceTimeTestSpatialDerivative (1,0) ψ (priceFibreCoordinates w) ∂jointMeasure) =
      ∫ w : Joint, a w.1 *
        (f (priceFibreCoordinates w) * deriv (β : ℝ → ℝ) w.2) ∂jointMeasure := by
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    dsimp only [ψ]
    rw [physicalTensorTest_derivative]
    change f (priceFibreCoordinates w) * (a w.1 * deriv (β : ℝ → ℝ) w.2) = _
    ring
  rw [hl, hr] at h
  exact h

end

end LSV.FluxEstimates
