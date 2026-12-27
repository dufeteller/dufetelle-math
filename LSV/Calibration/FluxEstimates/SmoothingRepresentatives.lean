/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.PriceSmoothing

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace LSV.FluxEstimates

noncomputable section

private abbrev E := ℝ × (ℝ × ℝ)
private abbrev plane : Measure (ℝ × ℝ) := volume.prod volume
private abbrev joint : Measure E := volume.prod plane
private abbrev window (J : Set ℝ) : Measure E := (volume.restrict J).prod plane

private theorem weak_priceDerivative_congr (J : Set ℝ) (hJ : IsOpen J)
    {f f' D D' : E → ℝ} (hf : f =ᵐ[window J] f') (hD : D =ᵐ[window J] D')
    (h : HasWindowWeakPriceDerivative J f D) :
    HasWindowWeakPriceDerivative J f' D' := by
  let U := J ×ˢ (univ : Set (ℝ × ℝ))
  have hU : IsOpen U := hJ.prod isOpen_univ
  have hμ : window J = joint.restrict U := Measure.restrict_prod_eq_prod_univ J
  rw [hμ] at hf hD
  have localTransport (a b : E → ℝ) (he : a =ᵐ[joint.restrict U] b)
      (ha : LocallyIntegrableOn a U joint) : LocallyIntegrableOn b U joint := by
    apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
    intro K hKU hK
    exact (ha.integrableOn_compact_subset hKU hK).congr
      (ae_mono (Measure.restrict_mono hKU le_rfl) he)
  refine ⟨localTransport _ _ hf h.1, localTransport _ _ hD h.2.1, ?_⟩
  intro ψ hψ
  have fieldEq (a b g : E → ℝ) (he : a =ᵐ[joint.restrict U] b)
      (hg : ∀ u ∉ U, g u = 0) : (fun u => a u * g u) =ᵐ[joint] fun u => b u * g u := by
    change ∀ᵐ u ∂joint.restrict U, a u = b u at he
    rw [ae_restrict_iff' hU.measurableSet] at he
    filter_upwards [he] with u hu
    by_cases hmem : u ∈ U
    · rw [hu hmem]
    · rw [hg u hmem, mul_zero, mul_zero]
  have hψ0 (u : E) (hu : u ∉ U) : ψ u = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hu (hψ hs))
  have hδ0 (u : E) (hu : u ∉ U) : LSV.spaceTimeTestSpatialDerivative (1,0) ψ u = 0 := by
    change fderiv ℝ (ψ : E → ℝ) u (0,(1,0)) = 0
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hs => hu (hψ hs)), zero_apply]
  rw [← integral_congr_ae (fieldEq _ _ _ hD hψ0),
      ← integral_congr_ae (fieldEq _ _ _ hf hδ0)]
  exact h.2.2 ψ hψ

private theorem ae_factor_lift (κ : Measure ℝ) [SFinite κ] {v v' : ℝ × ℝ → ℝ}
    (hv : v =ᵐ[κ.prod volume] v') :
    (fun u : E => v (u.1,u.2.2)) =ᵐ[κ.prod plane] fun u => v' (u.1,u.2.2) := by
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id κ).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)))).ae hv

private theorem ae_price_lift (κ : Measure ℝ) [SFinite κ] {v v' : ℝ × ℝ → ℝ}
    (hv : v =ᵐ[κ.prod volume] v') :
    (fun u : E => v (u.1,u.2.1)) =ᵐ[κ.prod plane] fun u => v' (u.1,u.2.1) := by
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id κ).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)))).ae hv

/-- The actual calibrated flux is well defined up to almost-everywhere
equality, including its completion on null-marginal fibres. -/
theorem smoothingCalibratedFlux_congr (κ : Measure ℝ) [SFinite κ]
    {p p' : E → ℝ} {v v' : ℝ × ℝ → ℝ}
    (hp : p =ᵐ[κ.prod plane] p') (hv : v =ᵐ[κ.prod volume] v') :
    smoothingCalibratedFlux p v =ᵐ[κ.prod plane] smoothingCalibratedFlux p' v' := by
  let m := measurePreserving_prodAssoc κ (volume : Measure ℝ) (volume : Measure ℝ)
  let w := fun u : E => v (u.1,u.2.2) * p u
  let w' := fun u : E => v' (u.1,u.2.2) * p' u
  have hw : w =ᵐ[κ.prod plane] w' := (ae_factor_lift κ hv).mul hp
  have hq := Measure.ae_ae_of_ae_prod (m.quasiMeasurePreserving.ae hp)
  have hA := Measure.ae_ae_of_ae_prod (m.quasiMeasurePreserving.ae hw)
  have hM : smoothingConditionalMoment p v =ᵐ[κ.prod volume]
      smoothingConditionalMoment p' v' := by
    filter_upwards [hq,hA] with tx hq' hA'
    unfold smoothingConditionalMoment
    change (fun y => p (tx.1,(tx.2,y))) =ᵐ[volume] (fun y => p' (tx.1,(tx.2,y))) at hq'
    change (fun y => v (tx.1,y) * p (tx.1,(tx.2,y))) =ᵐ[volume]
      (fun y => v' (tx.1,y) * p' (tx.1,(tx.2,y))) at hA'
    rw [integral_congr_ae hq', integral_congr_ae hA']
  exact hw.div (ae_price_lift κ hM)

/-- Translation in price preserves null sets, jointly with the shift.
A measurable hull allows arbitrary almost-everywhere representatives. -/
private theorem ae_shift_pair (κ : Measure ℝ) [SFinite κ]
    {p p' : E → ℝ} (hp : p =ᵐ[κ.prod plane] p') :
    ∀ᵐ u ∂(κ.prod plane).prod volume,
      p (u.1.1,(u.1.2.1-u.2,u.1.2.2)) = p' (u.1.1,(u.1.2.1-u.2,u.1.2.2)) := by
  let R : ℝ × E → E := fun u => (u.2.1,(u.2.2.1-u.1,u.2.2.2))
  have hRm : Measurable R := measurable_snd.fst.prodMk
    ((measurable_snd.snd.fst.sub measurable_fst).prodMk measurable_snd.snd.snd)
  obtain ⟨N,hNsub,hNm,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hN : ∀ᵐ w ∂κ.prod plane, w ∈ Nᶜ := ae_iff.mpr (by simpa using hNzero)
  have hpair : ∀ᵐ u ∂(volume : Measure ℝ).prod (κ.prod plane), R u ∈ Nᶜ := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hNm.compl.preimage hRm)).mpr
    apply ae_of_all
    intro z
    let e := (MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.addRight (-z)).prodCongr (MeasurableEquiv.refl ℝ))
    have he : MeasurePreserving e (κ.prod plane) (κ.prod plane) :=
      (MeasurePreserving.id κ).prod
        ((measurePreserving_add_right volume (-z)).prod (MeasurePreserving.id volume))
    have hh := he.quasiMeasurePreserving.ae hN
    change ∀ᵐ y ∂κ.prod plane, (y.1,(y.2.1 + -z,y.2.2)) ∈ Nᶜ at hh
    simpa only [R, sub_eq_add_neg, Set.mem_preimage] using hh
  have hswap := (Measure.measurePreserving_swap (μ := κ.prod plane)
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hpair
  filter_upwards [hswap] with u hu
  by_contra hn
  exact hu (hNsub hn)

/-- The literal convolution does not depend on the representative of
either the input density or the Lebesgue kernel. -/
theorem priceKernelSmooth_congr (κ : Measure ℝ) [SFinite κ]
    {p p' : E → ℝ} {K K' : ℝ → ℝ} (hp : p =ᵐ[κ.prod plane] p')
    (hK : K =ᵐ[volume] K') (h : ℝ) (hh : 0 < h) :
    priceKernelSmooth K h p =ᵐ[κ.prod plane] priceKernelSmooth K' h p' := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hh.ne')).ae hK
  have hscaled : dilatedKernel K h =ᵐ[volume] dilatedKernel K' h := by
    filter_upwards [hs] with z hz
    change K (h⁻¹ * z) = K' (h⁻¹ * z) at hz
    simpa only [dilatedKernel, div_eq_mul_inv, mul_comm z] using
      congrArg (fun c : ℝ => c / h) hz
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_shift_pair κ hp)] with u hu
  apply integral_congr_ae
  filter_upwards [hscaled,hu] with z hz hz'
  rw [hz,hz']

/-- The convolution estimate for Lebesgue representatives. All integrals
and fluxes in the conclusion are evaluated on the originally given fields. -/
theorem calibrated_priceKernelSmooth_L1_ae
    (δ T : ℝ) (p Dp Dw : E → ℝ) (v : ℝ × ℝ → ℝ)
    (K : ℝ → ℝ) (h β : ℝ) (hh : 0 < h) (hβ : 0 < β) :
    let J := Ioo δ T
    let κ := volume.restrict J
    let μ := window J
    AEMeasurable p μ → (∀ᵐ u ∂μ, 0 ≤ p u) →
    AEMeasurable v (κ.prod volume) → (∀ᵐ b ∂κ.prod volume, 0 < v b) →
    (∀ᵐ t ∂κ, (∫ z, p (t,z) ∂plane) = 1) →
    Integrable Dp μ → Integrable Dw μ →
    HasWindowWeakPriceDerivative J p Dp →
    HasWindowWeakPriceDerivative J (fun u : E => v (u.1,u.2.2) * p u) Dw →
    Integrable (fun u : E => v (u.1,u.2.2) ^ (-β) * p u) μ →
    (∀ᵐ z ∂volume, 0 ≤ K z) → Integrable K volume → (∫ z, K z) = 1 →
    Integrable (fun z => K z * |z|) volume →
    let p_h := priceKernelSmooth K h p
    let m₁ := ∫ z, K z * |z|
    (∀ᵐ t ∂κ, (∫ z, p_h (t,z) ∂plane) = 1) ∧
    Integrable (fun u => smoothingCalibratedFlux p_h v u -
      smoothingCalibratedFlux p v u) μ ∧
    (∫ u, |smoothingCalibratedFlux p_h v u - smoothingCalibratedFlux p v u| ∂μ) ≤
      h * m₁ * (∫ u, |Dp u| ∂μ) +
        2 * (∫ u : E, v (u.1,u.2.2) ^ (-β) * p u ∂μ) ^ (1 / (1 + β)) *
          (h * m₁ * ∫ u, |Dw u| ∂μ) ^ (β / (1 + β)) := by
  let J := Ioo δ T
  let κ : Measure ℝ := volume.restrict J
  let μ := window J
  dsimp only
  intro hpm hp0 hvm hv0 hpMass hDp hDw hpW hwW hB hK0 hKi hKmass hKfirst
  let P := fun u => max 0 (hpm.mk p u)
  let V := fun b => if 0 < hvm.mk v b then hvm.mk v b else 1
  let D := hDw.aestronglyMeasurable.aemeasurable.mk Dw
  let L := fun z => max 0 (hKi.aestronglyMeasurable.aemeasurable.mk K z)
  have hPm : Measurable P := measurable_const.max hpm.measurable_mk
  have hVm : Measurable V :=
    Measurable.ite (measurableSet_lt measurable_const hvm.measurable_mk)
      hvm.measurable_mk measurable_const
  have hV0 (b : ℝ × ℝ) : 0 < V b := by
    dsimp only [V]
    split <;> first | assumption | norm_num
  have hDm : Measurable D := hDw.aestronglyMeasurable.aemeasurable.measurable_mk
  have hLm : Measurable L := measurable_const.max
    hKi.aestronglyMeasurable.aemeasurable.measurable_mk
  have hpP : p =ᵐ[μ] P := by
    filter_upwards [hpm.ae_eq_mk, hp0] with u hu hu0
    simp only [P, ← hu, max_eq_right hu0]
  have hvV : v =ᵐ[κ.prod volume] V := by
    filter_upwards [hvm.ae_eq_mk, hv0] with b hb hb0
    simp only [V, ← hb, ite_eq_left hb0]
  have hDwD : Dw =ᵐ[μ] D := hDw.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hKL : K =ᵐ[volume] L := by
    filter_upwards [hKi.aestronglyMeasurable.aemeasurable.ae_eq_mk, hK0] with z hz hz0
    simp only [L, ← hz, max_eq_right hz0]
  have hPMass : ∀ᵐ t ∂κ, (∫ z, P (t,z) ∂plane) = 1 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpP, hpMass] with t ht htMass
    exact (integral_congr_ae ht).symm.trans htMass
  have hVlift := ae_factor_lift κ hvV
  have hWP : (fun u : E => v (u.1,u.2.2) * p u) =ᵐ[μ]
      fun u => V (u.1,u.2.2) * P u := hVlift.mul hpP
  have hBeq : (fun u : E => v (u.1,u.2.2) ^ (-β) * p u) =ᵐ[μ]
      fun u => V (u.1,u.2.2) ^ (-β) * P u := by
    filter_upwards [hVlift,hpP] with u hu hu'
    rw [hu, hu']
  have hLeq : (fun z => K z * |z|) =ᵐ[volume] fun z => L z * |z| := by
    filter_upwards [hKL] with z hz
    rw [hz]
  have result := calibrated_priceKernelSmooth_L1 δ T P Dp D V hPm (fun _ => le_max_left _ _)
    hVm hV0 hDm L h hh hLm (fun _ => le_max_left _ _) (hKi.congr hKL)
    ((integral_congr_ae hKL).symm.trans hKmass) (hKfirst.congr hLeq) β hβ
    hPMass hDp (hDw.congr hDwD)
    (weak_priceDerivative_congr J isOpen_Ioo hpP Filter.EventuallyEq.rfl hpW)
    (weak_priceDerivative_congr J isOpen_Ioo hWP hDwD hwW) (hB.congr hBeq)
  dsimp only at result
  have hconv := priceKernelSmooth_congr κ hpP hKL h hh
  constructor
  · filter_upwards [Measure.ae_ae_of_ae_prod hconv, result.1] with t ht ht'
    exact (integral_congr_ae ht).trans ht'
  · have hF := smoothingCalibratedFlux_congr κ hpP hvV
    have hFh := smoothingCalibratedFlux_congr κ hconv hvV
    refine ⟨result.2.1.congr (hFh.sub hF).symm,?_⟩
    have he : (fun u => |smoothingCalibratedFlux (priceKernelSmooth K h p) v u -
          smoothingCalibratedFlux p v u|) =ᵐ[μ]
        fun u => |smoothingCalibratedFlux (priceKernelSmooth L h P) V u -
          smoothingCalibratedFlux P V u| := by
      filter_upwards [hF,hFh] with u hf hfh
      rw [hf,hfh]
    have hDeq : (fun u => |Dw u|) =ᵐ[μ] fun u => |D u| :=
      hDwD.fun_comp (fun a : ℝ => |a|)
    change (∫ u, _ ∂μ) ≤ _
    rw [integral_congr_ae he, integral_congr_ae hBeq,
        integral_congr_ae hLeq, integral_congr_ae hDeq]
    exact result.2.2

end

end LSV.FluxEstimates
