/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedEntropyCurrents
import LSV.StrongExistence.PeriodicScalarFluxPrimitive

/-! Projection of the periodic calibrated equation onto the price circle,
including the initial term and allowing the marginal to vanish. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff NNReal

noncomputable section

namespace LSV

/-- Fubini on the original cylinder, grouped in time-price fibres. -/
theorem integral_activeRect_as_factor_fibres {T Lx Ly : ℝ} (F : ℝ × (ℝ × ℝ) → ℝ)
    (hF : Integrable F (activeRectMeasure T Lx Ly)) :
    (∫ w, F w ∂activeRectMeasure T Lx Ly) =
      ∫ tx : ℝ × ℝ, (∫ y in Icc 0 Ly, F (tx.1,(tx.2,y))) ∂activePriceMeasure T Lx := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  exact (e.integral_comp' F).symm.trans (integral_prod _ (e.integrable_comp_of_integrable hF))

/-- The factor average of the calibrated variance flux recovers the
true marginal, with the same identity on zero-mass fibres. -/
theorem calibrated_price_flux_fibre_mass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p v : X × Y → ℝ) (hp : Integrable p (μ.prod ν))
    (hv : Integrable (fun w => v w*p w) (μ.prod ν))
    (hn : 0 ≤ᵐ[μ.prod ν] p) {m : ℝ} (hm : 0 < m)
    (hb : ∀ᵐ w ∂μ.prod ν, m ≤ v w) :
    let q := fun x => ∫ y, p (x,y) ∂ν
    let N := fun x => ∫ y, v (x,y)*p (x,y) ∂ν
    ∀ᵐ x ∂μ, (∫ y, v (x,y)*p (x,y)/(N x/q x) ∂ν)=q x := by
  intro q N
  filter_upwards [hp.prod_right_ae,hv.prod_right_ae,Measure.ae_ae_of_ae_prod hb,
    Measure.ae_ae_of_ae_prod hn] with x hp hv hb hn
  by_cases hq : q x=0
  · simp [hq]
  have hqp : 0<q x := lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm hq)
  have hlo := integral_mono_ae (hp.const_mul m) hv
    ((hb.and hn).mono (fun y hy => mul_le_mul_of_nonneg_right hy.1 hy.2))
  rw [integral_const_mul] at hlo
  have hnz : N x≠0 := ((mul_pos hm hqp).trans_le hlo).ne'
  rw [integral_div]
  change N x/(N x/q x)=q x
  field_simp [hnz,hq]

/-- Calibration gives the integrated price flux even on fibres where the
marginal vanishes. -/
theorem PeriodicFisherDensity.priceFlux_marginal_of_nonnegative
    {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly) (d : ℝ → PeriodicLSVCoefficients)
    (q : ℝ × ℝ → ℝ) (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, p.density (tx.1,(tx.2,y)))=q tx)
    (v : ℝ × (ℝ × ℝ) → ℝ) (hv : ∀ w, v w=(d w.1).V w.2)
    {m : ℝ} (hm : 0 < m) (hb : ∀ᵐ w ∂activeRectMeasure T Lx Ly, m ≤ v w)
    (hi : Integrable (fun w => v w*p.density w) (activeRectMeasure T Lx Ly)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, p.priceFlux d (p.varianceMoment v q) (tx.1,(tx.2,y))) =
        (d tx.1).a tx.2*q tx := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let assoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have h := calibrated_price_flux_fibre_mass (activePriceMeasure T Lx) ν (p.density ∘ assoc)
    (v ∘ assoc) (e.integrable_comp_of_integrable (p.density_L2.integrable (by norm_num)))
    (e.integrable_comp_of_integrable hi) (e.quasiMeasurePreserving.ae p.nonnegative) hm
    (e.quasiMeasurePreserving.ae hb)
  filter_upwards [hq,h] with tx ht hh
  change (∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))/
    (p.varianceNumerator v tx/(∫ y in Icc 0 Ly, p.density (tx.1,(tx.2,y))))) =
      ∫ y in Icc 0 Ly, p.density (tx.1,(tx.2,y)) at hh
  rw [ht] at hh
  have he (y : ℝ) : p.priceFlux d (p.varianceMoment v q) (tx.1,(tx.2,y)) =
      (d tx.1).a tx.2*(v (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))/
        (p.varianceNumerator v tx/q tx)) := by
    unfold PeriodicFisherDensity.priceFlux PeriodicFisherDensity.varianceMoment
    rw [hv]
    ring
  simp_rw [he,integral_const_mul,hh]

/-- Testing the joint equation by price-only tests gives the scalar
circle equation with the original initial marginal. -/
theorem TestsPeriodicForward.price_projection {T Lx Ly : ℝ}
    (p P C H J : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ) (a : ℝ × ℝ → ℝ)
    (ip : Integrable p (activeRectMeasure T Lx Ly))
    (iP : Integrable P (activeRectMeasure T Lx Ly))
    (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hw : TestsPeriodicForward T Lx Ly p p₀ (periodicGeneratorJetFluxes P C H J))
    (hcal : ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, P (tx.1,(tx.2,y)))=a tx*priceMarginalDensity Ly p tx.1 tx.2)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hp : Function.Periodic ψ Lx)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β T=0) :
    (∫ tx, β' tx.1*ψ tx.2*priceMarginalDensity Ly p tx.1 tx.2 ∂activePriceMeasure T Lx) +
      (∫ tx, β tx.1/2*(deriv (deriv ψ) tx.2-deriv ψ tx.2)*
        (a tx*priceMarginalDensity Ly p tx.1 tx.2) ∂activePriceMeasure T Lx) +
      (∫ x in Icc 0 Lx, β 0*ψ x*marginal Ly p₀ x)=0 := by
  let φ := fun z : ℝ × ℝ => ψ z.1
  have hφ : ContDiff ℝ ∞ φ := hψ.comp contDiff_fst
  have hφper : PeriodicXY φ Lx Ly := ⟨fun _ => hp,fun _ _ => rfl⟩
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have dx (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      partialX (fun z => f z.1)=fun z => deriv f z.1 := by
    funext z
    exact (smooth_slice_derivative_x _ (hf.comp contDiff_fst) z.1 z.2).deriv.symm
  have dy (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      partialY (fun z => f z.1)=fun _ => 0 := by
    funext z
    exact (smooth_slice_derivative_y _ (hf.comp contDiff_fst) z.1 z.2).unique
      (hasDerivAt_const z.2 (f z.1))
  have hc' : Continuous (deriv ψ) := hψ'.continuous
  have hc'' : Continuous (deriv (deriv ψ)) := hψ'.continuous_deriv (by simp)
  have iTime : Integrable (fun w : ℝ × (ℝ × ℝ) => β' w.1*ψ w.2.1*p w)
      (activeRectMeasure T Lx Ly) := integrable_cylinder_continuousOn_mul
    ((hβ'.comp continuous_fst).mul (hψ.continuous.comp continuous_snd.fst)).continuousOn ip
  have i₁ := integrable_cylinder_continuousOn_mul
    (((hβ.continuous.comp continuous_fst).mul (hc'.comp continuous_snd.fst)).neg.div_const 2).continuousOn iP
  have i₂ := integrable_cylinder_continuousOn_mul
    (((hβ.continuous.comp continuous_fst).mul (hc''.comp continuous_snd.fst)).div_const 2).continuousOn iP
  have iF := (i₁.add i₂).congr (ae_of_all _ (fun w => by
    change -(β w.1*deriv ψ w.2.1)/2*P w+β w.1*deriv (deriv ψ) w.2.1/2*P w =
      β w.1/2*(deriv (deriv ψ) w.2.1-deriv ψ w.2.1)*P w
    ring))
  have hF :
      (∑ j : Fin 6, ∫ w, (β w.1*spatialTestJet φ j w.2)*
        periodicGeneratorJetFluxes P C H J j w ∂activeRectMeasure T Lx Ly) =
      ∫ w, β w.1/2*(deriv (deriv ψ) w.2.1-deriv ψ w.2.1)*P w ∂activeRectMeasure T Lx Ly := by
    simp only [spatialTestJet,periodicGeneratorJetFluxes,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,φ,dx ψ hψ,dx _ hψ',
      dy ψ hψ,dy _ hψ',dy (fun _ => 0) contDiff_const,mul_zero,zero_mul,integral_zero,add_zero,zero_add]
    rw [← integral_add (i₁.congr (ae_of_all _ (fun w => by dsimp; ring)))
      (i₂.congr (ae_of_all _ (fun w => by dsimp; ring)))]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by dsimp; ring)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) ((hψ.continuous.comp continuous_fst).const_mul (β 0)).continuousOn
  have iInit : Integrable (fun z : ℝ × ℝ => (β 0*ψ z.1)*p₀ z) (rectangleMeasure Lx Ly) :=
    i₀.bdd_mul ((hψ.continuous.comp continuous_fst).const_mul (β 0)).aestronglyMeasurable
      ((rectangleMeasure_ae_mem Lx Ly).mono hB)
  have hz := hw φ hφ hφper β β' K hβ hβ' hd hT
  unfold periodicForwardPairing at hz
  rw [hF] at hz
  change (∫ w, β' w.1*ψ w.2.1*p w ∂activeRectMeasure T Lx Ly) + _ + _ = 0 at hz
  rw [integral_activeRect_as_factor_fibres _ iTime,integral_activeRect_as_factor_fibres _ iF,
    show (∫ z, (β 0*φ z)*p₀ z ∂rectangleMeasure Lx Ly)=
      (∫ x in Icc 0 Lx, β 0*ψ x*marginal Ly p₀ x) by
        exact (integral_prod _ iInit).trans (integral_congr_ae
          (ae_of_all _ (fun x => integral_const_mul (β 0*ψ x) _)))] at hz
  simp_rw [integral_const_mul] at hz
  have hh := integral_congr_ae (hcal.mono (fun tx hx =>
    congrArg (β tx.1/2*(deriv (deriv ψ) tx.2-deriv ψ tx.2)*·) hx))
  rw [hh] at hz
  exact hz

/-- Normalizing the variance flux by the true cell marginal preserves the
joint (L^2) budget, including fibres with zero mass. -/
theorem calibrated_price_flux_memLp_two {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p v : X × Y → ℝ) (hp : MemLp p 2 (μ.prod ν)) (hv : AEStronglyMeasurable v (μ.prod ν))
    (hn : 0 ≤ᵐ[μ.prod ν] p) {m V : ℝ} (hm : 0 < m)
    (hb : ∀ᵐ w ∂μ.prod ν, v w ∈ Icc m V) :
    let q := fun x => ∫ y, p (x,y) ∂ν
    let N := fun x => ∫ y, v (x,y)*p (x,y) ∂ν
    MemLp (fun w : X × Y => v w*p w/(N w.1/q w.1)) 2 (μ.prod ν) := by
  intro q N
  let M := fun x => N x/q x
  have vtop : MemLp v ∞ (μ.prod ν) :=
    memLp_top_of_bound hv V (hb.mono (fun _ hw => (Real.norm_of_nonneg (hm.le.trans hw.1)).le.trans hw.2))
  have hN : MemLp (fun w => v w*p w) 2 (μ.prod ν) := vtop.mul hp
  have aM : AEMeasurable M μ :=
    (marginal_memLp_two μ ν _ hN).aemeasurable.div (marginal_memLp_two μ ν p hp).aemeasurable
  have hbl : ∀ᵐ x ∂μ, ‖(M x)⁻¹‖≤m⁻¹ := by
    filter_upwards [(hp.integrable (by norm_num)).prod_right_ae,(hN.integrable (by norm_num)).prod_right_ae,
      Measure.ae_ae_of_ae_prod hb,Measure.ae_ae_of_ae_prod hn] with x hi hvi hbx hnx
    have hq : 0≤q x := integral_nonneg_of_ae hnx
    by_cases h : q x=0
    · simp [M,h,inv_nonneg.mpr hm.le]
    have hq' := lt_of_le_of_ne hq (Ne.symm h)
    have hlo := integral_mono_ae (hi.const_mul m) hvi
      ((hbx.and hnx).mono (fun y hy => mul_le_mul_of_nonneg_right hy.1.1 hy.2))
    rw [integral_const_mul] at hlo
    have hb' : m≤M x := (le_div_iff₀ hq').2 hlo
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans hb'))]
    exact inv_anti₀ hm hb'
  have hInv : MemLp (fun w : X × Y => (M w.1)⁻¹) ∞ (μ.prod ν) :=
    memLp_top_of_bound aM.inv.aestronglyMeasurable.comp_fst m⁻¹ (Measure.quasiMeasurePreserving_fst.ae hbl)
  change MemLp (fun w : X × Y => v w*p w/M w.1) 2 (μ.prod ν)
  simp only [div_eq_mul_inv]
  exact hN.mul hInv

/-- All the price-marginal data needed by scalar uniqueness follow
from the weak periodic equation and its calibration identity. -/
theorem TestsPeriodicForward.price_tests_with_initial {T Lx Ly : ℝ}
    (p P C H J : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ) (a : ℝ × ℝ → ℝ)
    (ip : MemLp p 2 (activeRectMeasure T Lx Ly))
    (iP : Integrable P (activeRectMeasure T Lx Ly))
    (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hw : TestsPeriodicForward T Lx Ly p p₀ (periodicGeneratorJetFluxes P C H J))
    (hcal : ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, P (tx.1,(tx.2,y)))=a tx*priceMarginalDensity Ly p tx.1 tx.2)
    (ha : MemLp a ∞ (activePriceMeasure T Lx)) :
    let q := fun tx : ℝ × ℝ => priceMarginalDensity Ly p tx.1 tx.2
    MemLp q 2 (activePriceMeasure T Lx) ∧ TestsScalarFluxWithInitial T Lx q (a*q) (marginal Ly p₀) := by
  intro q
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have iq : MemLp q 2 (activePriceMeasure T Lx) :=
    marginal_memLp_two _ _ _ (ip.comp_measurePreserving e)
  have iaq : MemLp (a*q) 2 (activePriceMeasure T Lx) := ha.mul iq
  refine ⟨iq,?_⟩
  intro ψ hψ hper β hs
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport β.property.2 β.property.1 (by simp)
  have cβ' := β.property.1.continuous_deriv (by simp)
  have hβ (t : ℝ) := (β.property.1.differentiable (by simp) t).hasDerivAt
  have hβT : β T=0 :=
    Function.notMem_support.mp (fun h => (lt_irrefl T) (hs (subset_tsupport _ h)))
  have he := hw.price_projection p P C H J p₀ a (ip.integrable (by norm_num)) iP i₀
    hcal ψ hψ hper β (deriv (β : ℝ → ℝ)) K hK cβ' hβ hβT
  let μ := activeTimeMeasure T
  have it : ∀ᵐ t ∂μ, t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
  let ψ₂ := fun x => deriv (deriv ψ) x-deriv ψ x
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have cψ₂ : Continuous ψ₂ := (hψ'.continuous_deriv (by simp)).sub hψ'.continuous
  have hF (F : ℝ × ℝ → ℝ) (χ u : ℝ → ℝ) (iu : Continuous u) (ic : Continuous χ)
      (iF : Integrable F (activePriceMeasure T Lx)) :
      (∫ tx, u tx.1*χ tx.2*F tx ∂activePriceMeasure T Lx) =
       ∫ t, u t*(∫ x in Icc 0 Lx, F (t,x)*χ x) ∂μ := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) iu.continuousOn
    have hi : Integrable (fun tx : ℝ × ℝ => u tx.1*(F tx*χ tx.2)) (activePriceMeasure T Lx) :=
      (integrable_scalar_cell_mul F χ iF ic).bdd_mul
      (iu.comp continuous_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (it.mono hB))
    have hj : (∫ tx, u tx.1*χ tx.2*F tx ∂activePriceMeasure T Lx) =
        ∫ tx, u tx.1*(F tx*χ tx.2) ∂activePriceMeasure T Lx :=
      integral_congr_ae (ae_of_all _ (fun tx => by ring))
    rw [hj]
    refine (integral_prod _ hi).trans ?_
    apply integral_congr_ae
    exact ae_of_all _ (fun t => integral_const_mul (u t) _)
  have e₁ := hF q ψ (deriv (β : ℝ → ℝ)) cβ' hψ.continuous (iq.integrable (by norm_num))
  have e₂ := hF (a*q) ψ₂ (fun t => β t/2) (β.property.1.continuous.div_const 2) cψ₂
    (iaq.integrable (by norm_num))
  change (∫ tx, deriv (β : ℝ → ℝ) tx.1*ψ tx.2*q tx ∂activePriceMeasure T Lx) +
      (∫ tx, β tx.1/2*ψ₂ tx.2*(a*q) tx ∂activePriceMeasure T Lx) +
      (∫ x in Icc 0 Lx, β 0*ψ x*marginal Ly p₀ x)=0 at he
  rw [e₁,e₂] at he
  rw [← integral_const_mul]
  have h₀ : (∫ x in Icc 0 Lx, β 0*(marginal Ly p₀ x*ψ x)) =
      ∫ x in Icc 0 Lx, β 0*ψ x*marginal Ly p₀ x :=
    integral_congr_ae (ae_of_all _ (fun x => by ring))
  rw [h₀]
  simpa only [ψ₂,mul_div_right_comm] using he

end LSV
