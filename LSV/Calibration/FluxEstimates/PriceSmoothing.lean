/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.JointSlicing
import LSV.Calibration.FluxEstimates.SmoothingMass
import LSV.Calibration.FluxEstimates.KernelEnvelope
import LSV.Calibration.FluxEstimates.PublicCorollaries

open MeasureTheory Set Filter
open scoped ENNReal

namespace LSV.FluxEstimates

noncomputable section

private abbrev E := ℝ × (ℝ × ℝ)
private abbrev L := (ℝ × ℝ) × ℝ
private abbrev slab (κ : Measure ℝ) : Measure E := κ.prod (volume.prod volume)

private def priceAssoc : L ≃ᵐ E := MeasurableEquiv.prodAssoc
private def fibreAssoc : L ≃ᵐ E := priceFibreCoordinates.toHomeomorph.toMeasurableEquiv

private theorem priceAssoc_preserving (κ : Measure ℝ) [SFinite κ] :
    MeasurePreserving priceAssoc ((κ.prod volume).prod volume) (slab κ) :=
  measurePreserving_prodAssoc κ volume volume

private theorem fibreAssoc_preserving (κ : Measure ℝ) [SFinite κ] :
    MeasurePreserving fibreAssoc ((κ.prod volume).prod volume) (slab κ) :=
  priceFibreCoordinates_preserving κ

/-- The actual calibrated moment, with a positive completion on a null
marginal or an exceptional fibre. -/
def smoothingConditionalMoment (p : E → ℝ) (v : ℝ × ℝ → ℝ)
    (tx : ℝ × ℝ) : ℝ :=
  let q := ∫ y, p (tx.1,(tx.2,y))
  let A := ∫ y, v (tx.1,y) * p (tx.1,(tx.2,y))
  if 0 < q ∧ 0 < A then A / q else 1

def smoothingCalibratedFlux (p : E → ℝ) (v : ℝ × ℝ → ℝ) (w : E) : ℝ :=
  v (w.1,w.2.2) * p w / smoothingConditionalMoment p v (w.1,w.2.1)

def priceKernelSmooth (K : ℝ → ℝ) (h : ℝ) (p : E → ℝ) (w : E) : ℝ :=
  ∫ z, dilatedKernel K h z * p (w.1,(w.2.1-z,w.2.2))

private theorem probability_slices_integrable (κ : Measure ℝ) [IsFiniteMeasure κ]
    (p : E → ℝ) (hp : Measurable p) (h0 : ∀ w, 0 ≤ p w)
    (hm : ∀ᵐ t ∂κ, (∫ z, p (t,z) ∂volume.prod volume) = 1) :
    Integrable p (slab κ) := by
  apply (LSV.integrable_nonnegative_prod_of_fibre_bound κ (volume.prod volume) p
    (fun _ => 1) hp.aestronglyMeasurable (ae_of_all _ h0) (integrable_const 1) ?_).1
  filter_upwards [hm] with t ht
  refine ⟨?_, ht.le⟩
  by_contra hn
  rw [integral_undef hn] at ht
  exact zero_ne_one ht

private theorem integrable_conditionals_of_envelope (κ : Measure ℝ) [SFinite κ]
    (f : L → ℝ) (G : ℝ × ℝ → ℝ) (hfm : Measurable f) (hf0 : ∀ w, 0 ≤ f w)
    (hG : Integrable G (κ.prod volume))
    (hbound : ∀ᵐ w ∂(κ.prod volume).prod volume, f w ≤ G (w.1.1,w.2)) :
    ∀ᵐ tx ∂κ.prod volume, Integrable (fun y => f (tx,y)) volume := by
  have hh : ∀ᵐ tx ∂κ.prod volume, Integrable (fun y => G (tx.1,y)) volume :=
    (Measure.quasiMeasurePreserving_fst (μ := κ) (ν := (volume : Measure ℝ))).ae hG.prod_right_ae
  filter_upwards [hh, Measure.ae_ae_of_ae_prod hbound] with tx ht hb
  apply ht.mono' (hfm.comp measurable_prodMk_left).aestronglyMeasurable
  filter_upwards [hb] with y hy
  exact (Real.norm_of_nonneg (hf0 (tx,y))) ▸ hy

/-- The book's convolution bound for the actual density and the actual
denominator. All joint and conditional quantities come from the given fields. -/
theorem calibrated_priceKernelSmooth_L1
    (δ T : ℝ) (p Dp Dw : E → ℝ) (v : ℝ × ℝ → ℝ)
    (hpm : Measurable p) (hp0 : ∀ w, 0 ≤ p w)
    (hvm : Measurable v) (hv0 : ∀ ty, 0 < v ty)
    (hDwm : Measurable Dw)
    (K : ℝ → ℝ) (h : ℝ) (hh : 0 < h) (hKm : Measurable K) (hK0 : ∀ z, 0 ≤ K z)
    (hKi : Integrable K volume) (hKmass : (∫ z, K z) = 1)
    (hKfirst : Integrable (fun z => K z * |z|) volume)
    (β : ℝ) (hβ : 0 < β) :
    let J := Ioo δ T
    let κ := volume.restrict J
    let w := fun u : E => v (u.1,u.2.2) * p u
    (∀ᵐ t ∂κ, (∫ z, p (t,z) ∂volume.prod volume) = 1) →
    Integrable Dp (slab κ) → Integrable Dw (slab κ) →
    HasWindowWeakPriceDerivative J p Dp → HasWindowWeakPriceDerivative J w Dw →
    Integrable (fun u : E => (v (u.1,u.2.2)) ^ (-β) * p u) (slab κ) →
    let p_h := priceKernelSmooth K h p
    let m₁ := ∫ z, K z * |z|
    (∀ᵐ t ∂κ, (∫ z, p_h (t,z) ∂volume.prod volume) = 1) ∧
    Integrable (fun u => smoothingCalibratedFlux p_h v u -
      smoothingCalibratedFlux p v u) (slab κ) ∧
    (∫ u, |smoothingCalibratedFlux p_h v u - smoothingCalibratedFlux p v u| ∂slab κ) ≤
      h * m₁ * (∫ u, |Dp u| ∂slab κ) +
        2 * (∫ u : E, (v (u.1,u.2.2)) ^ (-β) * p u ∂slab κ) ^ (1 / (1 + β)) *
          (h * m₁ * ∫ u, |Dw u| ∂slab κ) ^ (β / (1 + β)) := by
  let J := Ioo δ T
  let κ : Measure ℝ := volume.restrict J
  let μr : Measure (ℝ × ℝ) := κ.prod volume
  let k := kernelLaw (dilatedKernel K h)
  let w := fun u : E => v (u.1,u.2.2) * p u
  change _ → Integrable Dp (slab κ) → Integrable Dw (slab κ) →
    HasWindowWeakPriceDerivative J p Dp → HasWindowWeakPriceDerivative J w Dw → _ → _
  intro hpMass hDp hDw hpWeak hwWeak hB
  have hpI := probability_slices_integrable κ p hpm hp0 hpMass
  have hKdata := dilatedKernel_first_moment K h hh hKm hK0 hKi hKmass hKfirst
  letI : IsProbabilityMeasure k := hKdata.1
  let pa := smoothPriceBy k p
  have hpaM : Measurable pa := smoothPriceBy_measurable k p hpm
  have hpa0 : ∀ u, 0 ≤ pa u := smoothPriceBy_nonnegative k p hp0
  have hpaEq : pa = priceKernelSmooth K h p := funext (smoothPriceBy_kernel p K h hh hKm hK0)
  have hpaMass : ∀ᵐ t ∂κ, (∫ z, pa (t,z) ∂volume.prod volume) = 1 := by
    filter_upwards [hpMass, hpI.prod_right_ae] with t ht hi
    exact (smoothPriceBy_time_mass k p t hpm hp0 hi).trans ht
  have hpaI := probability_slices_integrable κ pa hpaM hpa0 hpaMass
  let mp := priceAssoc_preserving κ
  let mf := fibreAssoc_preserving κ
  let e := priceAssoc.trans fibreAssoc.symm
  have he : MeasurePreserving e (μr.prod volume) (μr.prod volume) :=
    (MeasurePreserving.symm fibreAssoc mf).comp mp
  let pf := p ∘ fibreAssoc
  let wf := w ∘ fibreAssoc
  let df := Dp ∘ fibreAssoc
  let dw := Dw ∘ fibreAssoc
  have hpfI : Integrable pf (μr.prod volume) := mf.integrable_comp_of_integrable hpI
  have hdfI : Integrable df (μr.prod volume) := mf.integrable_comp_of_integrable hDp
  have hdwI : Integrable dw (μr.prod volume) := mf.integrable_comp_of_integrable hDw
  have hpSec := hpfI.prod_right_ae
  have hwSec : ∀ᵐ b ∂μr, Integrable (fun x => wf (b,x)) volume :=
    hpSec.mono fun b hb => hb.const_mul (v b)
  have hps := weak_priceDerivative_fibres J isOpen_Ioo p Dp hpWeak hpSec hdfI.prod_right_ae
  have hws := weak_priceDerivative_fibres J isOpen_Ioo w Dw hwWeak hwSec hdwI.prod_right_ae
  have hpfm : Measurable pf := hpm.comp fibreAssoc.measurable
  have hwfm : Measurable wf := (hvm.comp measurable_fst).mul hpfm
  have hdwm : Measurable dw := hDwm.comp fibreAssoc.measurable
  have hpc := sectionwise_convolution_error μr k pf df hpfm hdfI
    hKdata.2.1 (hpSec.and hps)
  have hwc := sectionwise_convolution_error μr k wf dw hwfm hdwI
    hKdata.2.1 (hwSec.and hws)
  let G := fun b : ℝ × ℝ => ∫ x, |dw (b,x)|
  have hG := sectionwise_upper_envelope μr wf dw hwfm hdwm hdwI (hwSec.and hws)
  have hGm : Measurable G :=
    (continuous_abs.measurable.comp hdwm).stronglyMeasurable.integral_prod_right'.measurable
  have hGconv := shiftAverage_preserves_envelope μr k wf G hwfm hGm hG.2 hwc.1
  have hcomm (u : L) : shiftAverage k wf u =
      v u.1 * (pa ∘ fibreAssoc) u :=
    shiftAverage_const_parameter k pf v u
  have hvIn : Measurable (fun u : L => v (u.1.1,u.2)) :=
    hvm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hPbound : ∀ᵐ u : L ∂μr.prod volume,
      v (u.1.1,u.2) * p (priceAssoc u) ≤ G (u.1.1,u.2) :=
    he.quasiMeasurePreserving.ae hG.2
  have hQbound : ∀ᵐ u : L ∂μr.prod volume,
      v (u.1.1,u.2) * pa (priceAssoc u) ≤ G (u.1.1,u.2) := by
    filter_upwards [he.quasiMeasurePreserving.ae hGconv] with u hu
    rw [hcomm] at hu
    exact hu
  let P : DensityData μr volume := {
    p := p ∘ priceAssoc
    v := fun u => v (u.1.1,u.2)
    mp := hpm.comp priceAssoc.measurable
    mv := hvIn
    ip := mp.integrable_comp_of_integrable hpI
    p0 := fun u => hp0 _
    vpos := fun _ => hv0 _
    section_integrable :=
      (integrable_conditionals_of_envelope κ _ G (hvIn.mul (hpm.comp priceAssoc.measurable))
        (fun _ => mul_nonneg (hv0 _).le (hp0 _)) hG.1 hPbound).mono (fun _ hi _ => hi)
  }
  let Q : DensityData μr volume := {
    p := pa ∘ priceAssoc
    v := P.v
    mp := hpaM.comp priceAssoc.measurable
    mv := hvIn
    ip := mp.integrable_comp_of_integrable hpaI
    p0 := fun u => hpa0 _
    vpos := fun _ => hv0 _
    section_integrable :=
      (integrable_conditionals_of_envelope κ _ G (hvIn.mul (hpaM.comp priceAssoc.measurable))
        (fun _ => mul_nonneg (hv0 _).le (hpa0 _)) hG.1 hQbound).mono (fun _ hi _ => hi)
  }
  have hB' : Integrable (P.inverseBudget β) (μr.prod volume) :=
    mp.integrable_comp_of_integrable hB
  have hwDiff : Integrable (fun z => P.f z - Q.f z) (μr.prod volume) := by
    have hi := he.integrable_comp_of_integrable hwc.2.1
    have hi' := hi.neg
    convert hi' using 1
    funext u
    change P.f u - Q.f u = -(shiftAverage k wf (e u) - wf (e u))
    rw [hcomm]
    change P.f u - Q.f u = -(Q.f u - P.f u)
    ring
  have hpcInt : (∫ z, |P.p z - Q.p z| ∂μr.prod volume) =
      ∫ z, |shiftAverage k pf z - pf z| ∂μr.prod volume := by
    rw [← he.integral_comp' (fun z => |shiftAverage k pf z - pf z|)]
    exact integral_congr_ae (ae_of_all _ fun u => abs_sub_comm _ _)
  have hwcInt : (∫ z, |P.f z - Q.f z| ∂μr.prod volume) =
      ∫ z, |shiftAverage k wf z - wf z| ∂μr.prod volume := by
    rw [← he.integral_comp' (fun z => |shiftAverage k wf z - wf z|)]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only
    rw [hcomm]
    exact abs_sub_comm _ _
  have hxD := mf.integral_comp' (fun z => |Dp z|)
  have hwD := mf.integral_comp' (fun z => |Dw z|)
  have hpb : (∫ z, |P.p z - Q.p z| ∂μr.prod volume) ≤
      h * (∫ z, K z * |z|) * (∫ z, |Dp z| ∂slab κ) := by
    rw [hpcInt, ← hxD, ← hKdata.2.2]
    exact hpc.2.2
  have hwb : (∫ z, |P.f z - Q.f z| ∂μr.prod volume) ≤
      h * (∫ z, K z * |z|) * (∫ z, |Dw z| ∂slab κ) := by
    rw [hwcInt, ← hwD, ← hKdata.2.2]
    exact hwc.2.2
  have hflux := smoothing_flux_from_errors P Q β _ _
    hβ hB' hwDiff hpb hwb
  have hmassB : (∫ u, P.inverseBudget β u ∂μr.prod volume) =
      ∫ u : E, (v (u.1,u.2.2)) ^ (-β) * p u ∂slab κ :=
    mp.integral_comp' (fun u : E => (v (u.1,u.2.2)) ^ (-β) * p u)
  rw [hmassB] at hflux
  have hactual : (fun u => Q.F u - P.F u) =ᵐ[μr.prod volume]
      fun u => smoothingCalibratedFlux pa v (priceAssoc u) -
        smoothingCalibratedFlux p v (priceAssoc u) := by
    filter_upwards [P.F_quotient, Q.F_quotient] with u hu hv
    change Q.F u - P.F u = Q.f u / Q.M u.1 - P.f u / P.M u.1
    rw [hu,hv]
  have hFi := (Q.flux_data.1.sub P.flux_data.1).congr hactual
  have hF : Integrable (fun u => smoothingCalibratedFlux pa v u -
      smoothingCalibratedFlux p v u) (slab κ) :=
    (mp.integrable_comp_emb priceAssoc.measurableEmbedding).mp hFi
  have hnorm : (∫ u, |smoothingCalibratedFlux pa v u -
      smoothingCalibratedFlux p v u| ∂slab κ) =
      ∫ u, |P.F u - Q.F u| ∂μr.prod volume := by
    rw [← mp.integral_comp' (fun u => |smoothingCalibratedFlux pa v u -
      smoothingCalibratedFlux p v u|)]
    apply integral_congr_ae
    filter_upwards [hactual] with u hu
    change |smoothingCalibratedFlux pa v (priceAssoc u) -
      smoothingCalibratedFlux p v (priceAssoc u)| = |P.F u - Q.F u|
    rw [← hu, abs_sub_comm]
  rw [← hpaEq]
  exact ⟨hpaMass, hF, hnorm.le.trans hflux⟩

end

end LSV.FluxEstimates
