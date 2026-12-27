/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarResolventDriftEvolution
import LSV.StrongExistence.ScalarResolventDriftBound
import LSV.ScalarDensityEnergyChainL2
import LSV.ScalarEnergyBoundaryTrace

/-! Scalar weak uniqueness with bounded Borel drift and elliptic
variance, once an L² occupation density has been established. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3600000

namespace LSV

/-- Two scalar probability solutions with the same initial law and L²
occupation densities have identical marginals. The energy evolution
comes from their tested equations. -/
theorem scalar_weak_uniqueness_with_drift_L2
    (q r : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hr : Continuous r)
    (a b p w : ℝ × ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) (hw : Measurable w)
    (hp0 : ∀ z, 0 ≤ p z) (hw0 : ∀ z, 0 ≤ w z)
    {T amin amax B : ℝ} (hamin : 0 < amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (hQ : HasScalarWeakEquationWithDrift q a b T) (hR : HasScalarWeakEquationWithDrift r a b T)
    (hps : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun x => p (t,x)) ∧ (∫ x, p (t,x)) = 1)
    (hws : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun x => w (t,x)) ∧ (∫ x, w (t,x)) = 1)
    (hdenp : ∀ᵐ t ∂volume.restrict (Ioc 0 T), volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ))
    (hdenw : ∀ᵐ t ∂volume.restrict (Ioc 0 T), volume.withDensity (fun x => ENNReal.ofReal (w (t,x))) = (r t : Measure ℝ))
    (hp₂ : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hw₂ : MemLp w 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hzero : q 0 = r 0) : ∀ t ∈ Icc 0 T, q t=r t := by
  let κ := volume.restrict (Ioc (0 : ℝ) T)
  let c := fun z => b z+a z/2
  let U := scalarResolventTimeFieldWithDrift a b p
  let V := scalarResolventTimeFieldWithDrift a b w
  let D := fun z => U z-V z
  let W := fun z => p z-w z
  let E := fun t => scalarResolventEnergy (q t) (r t)
  let G := fun t => ∫ x, a (t,x)*W (t,x)*
    (scalarResolventTransportPotential (q t) x-scalarResolventTransportPotential (r t) x-W (t,x)) +
      (2*b (t,x)+a (t,x))*W (t,x)*
        (scalarResolventPotentialGradient (q t) x-scalarResolventPotentialGradient (r t) x)
  have hab (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |a (t,x)| ≤ amax ∧ |b (t,x)| ≤ B := by
    obtain ⟨hA,hB⟩ := hAB t ht x
    exact ⟨by rw [abs_of_nonneg (hamin.le.trans hA.1)]; exact hA.2, hB⟩
  obtain ⟨hU₁,hU₂,hUp⟩ := hQ.resolvent_time_field hq ha hb hab p hp hp0 hps hdenp hp₂
  obtain ⟨hV₁,hV₂,hVp⟩ := hR.resolvent_time_field hr ha hb hab w hw hw0 hws hdenw hw₂
  have hc : Measurable c := hb.add (ha.div_const 2)
  have hD₂ : MemLp D 2 (κ.prod volume) := hU₂.sub hV₂
  have hW₂ : MemLp W 2 (κ.prod volume) := hp₂.sub hw₂
  have hD : Measurable D :=
    (scalarResolventTimeFieldWithDrift_measurable a b p ha hb hp).sub
      (scalarResolventTimeFieldWithDrift_measurable a b w ha hb hw)
  have hprimitive := scalar_time_primitive_sub
    (fun z => scalarResolventPotential (q z.1) z.2) (fun z => scalarResolventPotential (r z.1) z.2)
    U V T hU₁ hV₁ hUp hVp
  have hFG : (fun t => 2 * ∫ x, D (t,x)*W (t,x)) =ᵐ[κ] G := by
    filter_upwards [hps,hws,hdenp,hdenw,hp₂.integrable_sq.prod_right_ae,hw₂.integrable_sq.prod_right_ae,
      ae_restrict_mem measurableSet_Ioc] with t hp' hw' hdp hdw hpSq hwSq ht
    have hpt : Measurable (fun x => p (t,x)) := hp.comp (measurable_const.prodMk measurable_id)
    have hwt : Measurable (fun x => w (t,x)) := hw.comp (measurable_const.prodMk measurable_id)
    have hpt₂ := (memLp_two_iff_integrable_sq hpt.aestronglyMeasurable).2 hpSq
    have hwt₂ := (memLp_two_iff_integrable_sq hwt.aestronglyMeasurable).2 hwSq
    let at' := fun x => a (t,x)
    let ct' := fun x => c (t,x)
    have hat : Measurable at' := ha.comp (measurable_const.prodMk measurable_id)
    have hct : Measurable ct' := hc.comp (measurable_const.prodMk measurable_id)
    have haB (x) : ‖at' x‖ ≤ amax := by
      change ‖a (t,x)‖ ≤ amax
      rw [Real.norm_eq_abs]
      exact (hab t (Ioc_subset_Icc_self ht) x).1
    have hcB (x) : ‖ct' x‖ ≤ B+amax/2 := by
      change ‖b (t,x)+a (t,x)/2‖ ≤ _
      rw [Real.norm_eq_abs]
      obtain ⟨ha',hb'⟩ := hab t (Ioc_subset_Icc_self ht) x
      refine (abs_add_le ..).trans ?_
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add hb' (div_le_div_of_nonneg_right ha' (by norm_num))
    let f := fun x => at' x * W (t,x)
    let g := fun x => ct' x * W (t,x)
    have hi : Integrable (fun x => W (t,x)) := hp'.1.sub hw'.1
    have h₂ : MemLp (fun x => W (t,x)) 2 volume := hpt₂.sub hwt₂
    have hfi : Integrable f := hi.bdd_mul hat.aestronglyMeasurable (ae_of_all _ haB)
    have hgi : Integrable g := hi.bdd_mul hct.aestronglyMeasurable (ae_of_all _ hcB)
    have hf₂ : MemLp f 2 volume := h₂.of_le_mul (hat.aestronglyMeasurable.mul h₂.aestronglyMeasurable) (c := amax)
      (ae_of_all _ (fun x => by
        change ‖at' x*W (t,x)‖ ≤ amax * ‖W (t,x)‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (haB x) (norm_nonneg _)))
    have hg₂ : MemLp g 2 volume := h₂.of_le_mul (hct.aestronglyMeasurable.mul h₂.aestronglyMeasurable) (c := B+amax/2)
      (ae_of_all _ (fun x => by
        change ‖ct' x*W (t,x)‖ ≤ (B+amax/2) * ‖W (t,x)‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcB x) (norm_nonneg _)))
    have hd (x : ℝ) : D (t,x) = scalarResolventTimeField f x + scalarResolventDriftField g x := by
      change U (t,x)-V (t,x) = _
      dsimp only [U,V,scalarResolventTimeFieldWithDrift,f,g,W,at',ct',c]
      simp_rw [mul_sub]
      rw [scalarResolventTimeField_sub _ _
        (hp'.1.bdd_mul hat.aestronglyMeasurable (ae_of_all _ haB))
        (hw'.1.bdd_mul hat.aestronglyMeasurable (ae_of_all _ haB)),
        scalarResolventDriftField_sub _ _
        (hp'.1.bdd_mul hct.aestronglyMeasurable (ae_of_all _ hcB))
        (hw'.1.bdd_mul hct.aestronglyMeasurable (ae_of_all _ hcB))]
      ring
    have haPair := scalarResolventTimeField_energy_pairing (q t) (r t) (fun x => p (t,x)) (fun x => w (t,x))
      f hpt hwt (fun x => hp0 _) (fun x => hw0 _) hp'.1 hw'.1 hpt₂ hwt₂ hfi hf₂ hdp hdw
    have hbPair := scalarResolventDriftField_energy_pairing (q t) (r t) (fun x => p (t,x)) (fun x => w (t,x))
      g hpt hwt (fun x => hp0 _) (fun x => hw0 _) hp'.1 hw'.1 hgi hdp hdw
    have hFi : Integrable (fun x => scalarResolventTimeField f x * W (t,x)) :=
      (scalarResolventTimeField_memLp_two f hfi hf₂).integrable_mul h₂
    have hGi : Integrable (fun x => scalarResolventDriftField g x * W (t,x)) :=
      (scalarResolventDriftField_memLp_two g hgi hg₂).integrable_mul h₂
    have hAi : Integrable (fun x => f x *
        (scalarResolventTransportPotential (q t) x - scalarResolventTransportPotential (r t) x - W (t,x))) :=
      hf₂.integrable_mul (((scalarResolventTransportPotential_memLp_two (q t)).sub
        (scalarResolventTransportPotential_memLp_two (r t))).sub h₂)
    have hBi : Integrable (fun x => g x * (scalarResolventPotentialGradient (q t) x -
        scalarResolventPotentialGradient (r t) x)) := hg₂.integrable_mul ((scalarResolventPotentialGradient_memLp_two (q t)).sub
      (scalarResolventPotentialGradient_memLp_two (r t)))
    change 2 * (∫ x, D (t,x)*W (t,x)) = G t
    simp_rw [hd,add_mul]
    rw [integral_add hFi hGi, mul_add, haPair, hbPair, ← integral_const_mul, ← integral_add hAi (hBi.const_mul 2)]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp [f,g,at',ct',c]; ring)
  have hG : IntegrableOn G (Ioc 0 T) :=
    ((hD₂.integrable_mul hW₂).integral_prod_left.const_mul 2).congr hFG
  have hEI : ∀ c d, 0<c → c<d → d<T → E d-E c = ∫ s in c..d,G s := by
    intro c d hc hcd hd
    have hh := scalar_density_energy_chain_L2_interior q r hq hr p w D hp hw hD hp0 hw0 T
      (hps.mono (fun _ h => h.1)) (hws.mono (fun _ h => h.1)) hdenp hdenw hp₂ hw₂ hD₂ hprimitive c d hc hcd hd
    rw [hh, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hcd.le]
    have hsub : Ioc c d ⊆ Ioc 0 T :=
      fun _ hs => ⟨hc.trans hs.1, hs.2.trans hd.le⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub hFG
  have hEC : Continuous E := scalarResolventEnergy_continuous.comp (hq.prodMk hr)
  have hGI : IntegrableOn G (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hG
  exact scalarResolvent_laws_equal_of_drift_energy_evolution q r hq hr a b W ha hb hamin hAB
    (hW₂.integrable_sq.prod_right_ae.mono (fun t ht =>
      (memLp_two_iff_integrable_sq (((hp.sub hw).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).2 ht))
    hzero hG (scalar_energy_identity_to_both_endpoints E G T hEC hGI hEI)

end LSV
