/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedEntropyCurrents
import LSV.StrongExistence.WeakCalibratedEntropyFields
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Common weighted entropy fields and weak fluxes for a Fisher density
with a smooth positive price marginal on the closed periodic cell. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV.PeriodicFisherDensity

set_option maxHeartbeats 1000000 in
/-- Construct the integrable fields of (15.34) and the weak flux derivatives
from the actual conditional variance and a positive scalar marginal. -/
theorem calibrated_entropy_fields {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)
    (d : ℝ → PeriodicLSVCoefficients) (q qx : ℝ × ℝ → ℝ)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T)
    {v₀ v₁ : ℝ} (hv₀ : 0 < v₀)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, marginal Ly (fun z => p.density (tx.1,z)) tx.2=q tx)
    (cq : ContinuousOn q (Icc 0 T ×ˢ Icc 0 Lx))
    (cqx : ContinuousOn qx (Icc 0 T ×ˢ Icc 0 Lx))
    (qpos : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, 0 < q tx)
    (cqxμ : AEMeasurable qx (activePriceMeasure T Lx))
    (hQx : ∀ᵐ t ∂activeTimeMeasure T,
      HasPeriodicIntervalWeakDerivative Lx (fun x => q (t,x)) (fun x => qx (t,x))) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let M := p.varianceMoment V q
    let mLog := p.varianceMomentLogDerivative V Vx q qx
    let S := fun tx => qx tx/q tx
    let n := p.tiltedVarianceLogDerivative V Vx
    let μ := activeRectMeasure T Lx Ly
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d M)
      (p.priceFluxDerivative d M mLog) (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d M) (p.mixedFluxDerivative d M) (0,1) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.factorFlux d) (p.factorFluxDerivative d) (0,1) ∧
    Integrable (p.driftFlux d) μ ∧ (∀ j, Integrable (p.forwardFluxes d M j) μ) ∧
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) ∧
    MemLp (PeriodicFisherDensity.entropyVolatility d M) ∞ μ ∧
    MemLp (p.entropyPriceField d M S mLog n) 2 μ ∧
    MemLp (p.entropyFactorField d) 2 μ ∧
    MemLp (p.entropyPriceSource d M S n) 2 μ ∧
    MemLp (p.entropyFactorSource d) 2 μ ∧
    MemLp mLog 2 (activePriceMeasure T Lx) ∧ MemLp n ∞ (activePriceMeasure T Lx) ∧
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => Real.log (M (t,x))) (fun x => mLog (t,x))) ∧
    MemLp (fun w => (PeriodicFisherDensity.entropyVolatility d M w)⁻¹) ∞ μ := by
  intro V Vx M mLog S n μ
  let R := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let U := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hs : R ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx ∈ U :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have cV : ContinuousOn V R := hd.variance.continuousOn.mono hs
  have cVx : ContinuousOn Vx R :=
    (continuousOn_spatial_fderiv hT (hd.variance.of_le (by simp)) (1,0)).mono hs
  have cS : ContinuousOn S U := cqx.div cq (fun tx hw => (qpos tx hw).ne')
  have kU : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have kR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hzero : (0,0) ∈ U := ⟨⟨le_rfl,hT.le⟩,⟨le_rfl,hx.le⟩⟩
  obtain ⟨tx₀,h₀,hmin⟩ := kU.exists_isMinOn ⟨(0,0),hzero⟩ cq
  let q₀ := q tx₀
  have hq₀ : 0 < q₀ := qpos tx₀ h₀
  obtain ⟨q₁,hmax⟩ := kU.exists_bound_of_continuousOn cq
  obtain ⟨B,hS⟩ := kU.exists_bound_of_continuousOn cS
  have hq₁ : 0 ≤ q₁ := (norm_nonneg _).trans (hmax _ hzero)
  have hb : ∀ᵐ tx ∂activePriceMeasure T Lx, q tx ∈ Icc q₀ q₁ ∧ |qx tx/q tx| ≤ B :=
    ht.mono (fun tx hw => ⟨⟨hmin hw,(le_abs_self _).trans (hmax tx hw)⟩,hS tx hw⟩)
  have cqμ : AEStronglyMeasurable q (activePriceMeasure T Lx) := by
    unfold activePriceMeasure activeTimeMeasure
    rw [Measure.prod_restrict]
    exact (cq.mono (fun _ hw => ⟨Ioc_subset_Icc_self hw.1,hw.2⟩)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Icc)
  have hvx (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) :
      ContDiff ℝ 1 (fun x => V (t,(x,y))) ∧ Function.Periodic (fun x => V (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => V (t,(z,y))) (Vx (t,(x,y))) x := by
    refine ⟨((d t).sV.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const),?_,?_⟩
    · rw [← perX t ht]
      exact (d t).per_V.1 y
    · exact fun x => smooth_slice_derivative_x _ (d t).sV x y
  have v₁b := memLp_top_of_continuousOn_cylinder cV
  have vxb := memLp_top_of_continuousOn_cylinder cVx
  obtain ⟨hM,hmom,_,_,hmLog⟩ := p.varianceMoment_sobolev hx hy V Vx q qx hv₀ hq₀ hq₁
    hvx v₁b vxb hv cqμ cqxμ.aestronglyMeasurable hQx hq hb
  have hMpos : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx := hM.mono (fun _ hw => hv₀.trans_le hw.1)
  have idM : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => M (t,x)*mLog (t,x)) := by
    filter_upwards [hmom,Measure.ae_ae_of_ae_prod hMpos] with t hm hp
    refine hm.1.congr Filter.EventuallyEq.rfl ?_
    exact hp.mono (fun x hx' => by
      change p.varianceMomentDerivative V Vx q qx (t,x)=
        M (t,x)*(p.varianceMomentDerivative V Vx q qx (t,x)/M (t,x))
      field_simp [hx'.ne'])
  have iv : Integrable (fun w => V w*p.density w) μ :=
    (v₁b.fun_mul (r := 2) p.density_L2).integrable (by norm_num)
  have ivx : Integrable (fun w => Vx w*p.density w) μ :=
    (vxb.fun_mul (r := 2) p.density_L2).integrable (by norm_num)
  have Nmeas : AEStronglyMeasurable (p.varianceNumerator V) (activePriceMeasure T Lx) :=
    (e.integrable_comp_of_integrable iv).integral_prod_left.aestronglyMeasurable
  have MMeas : AEStronglyMeasurable M (activePriceMeasure T Lx) :=
    (Nmeas.aemeasurable.div cqμ.aemeasurable).aestronglyMeasurable
  have bq : ∀ᵐ tx ∂activePriceMeasure T Lx, CommonMarginal.priceMarginalDensity Ly p.density tx.1 tx.2≤q₁ := by
    filter_upwards [hq,hb] with tx hq' hb'
    change CommonMarginal.priceMarginalDensity Ly p.density tx.1 tx.2=q tx at hq'
    rw [hq']
    exact hb'.1.2
  obtain ⟨hP,hC,hH,hD,hW⟩ := p.calibratedFluxDerivatives d M mLog hT hx hy perX perY hd hv₀
    MMeas (hM.mono (fun _ hw => hw.1)) idM hmLog bq
  obtain ⟨Bx,hBx⟩ := kR.exists_bound_of_continuousOn cVx
  have nL := p.tiltedVarianceLogDerivative_memLp_top V Vx q hv₀ hq₀
    (hb.mono (fun _ hw => hw.1.1)) hq hv
    ((active_rect_ae_cylinder T Lx Ly).mono (fun w hw => hBx w hw)) iv ivx
  have topLift (G : ℝ × ℝ → ℝ) (hG : MemLp G ∞ (activePriceMeasure T Lx)) :
      MemLp (fun w : ℝ × (ℝ × ℝ) => G (w.1,w.2.1)) ∞ μ :=
    PeriodicFisherDensity.memLp_top_price_lift hG.aestronglyMeasurable _ (ae_le_lpNorm_exponent_top hG)
  have bn := topLift n nL
  have bM : MemLp (fun w : ℝ × (ℝ × ℝ) => M (w.1,w.2.1)) ∞ μ :=
    PeriodicFisherDensity.memLp_top_price_lift MMeas v₁ (hM.mono (fun tx hw => by
      rw [Real.norm_of_nonneg (hv₀.le.trans hw.1)]
      exact hw.2))
  have bIr : MemLp (fun w : ℝ × (ℝ × ℝ) => (Real.sqrt (M (w.1,w.2.1)))⁻¹) ∞ μ :=
    PeriodicFisherDensity.memLp_top_price_lift
      (Real.continuous_sqrt.comp_aestronglyMeasurable MMeas).aemeasurable.inv.aestronglyMeasurable
      (Real.sqrt v₀)⁻¹ (hM.mono (fun tx hw => by
        change ‖(Real.sqrt (M tx))⁻¹‖ ≤ (Real.sqrt v₀)⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hv₀) (Real.sqrt_le_sqrt hw.1)))
  let a := fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1
  let η := fun w : ℝ × (ℝ × ℝ) => (d w.1).eta w.2.2
  let ρ := fun w : ℝ × (ℝ × ℝ) => (d w.1).rho w.2
  let σ := PeriodicFisherDensity.entropyVolatility d M
  have ca : ContinuousOn a R := hd.price.continuousOn.comp
    (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have cη : ContinuousOn η R := hd.factor.continuousOn.comp
    (continuous_fst.prodMk continuous_snd.snd).continuousOn (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have cρ : ContinuousOn ρ R := hd.correlation.continuousOn.mono hs
  have cB (G : ℝ × (ℝ × ℝ) → ℝ) (hG : ContinuousOn G R) : MemLp G ∞ μ :=
    memLp_top_of_continuousOn_cylinder hG
  have prodB (G H : ℝ × (ℝ × ℝ) → ℝ) (hG : MemLp G ∞ μ) (hH : MemLp H ∞ μ) :
      MemLp (fun w => G w*H w) ∞ μ := hG.fun_mul hH
  have vInv : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => (V w)⁻¹) R :=
    cV.inv₀ (fun w _ => ((d w.1).pV w.2).ne')
  have bσ : MemLp σ ∞ μ := by
    have hh := prodB _ _ (cB _ (Real.continuous_sqrt.comp_continuousOn (ca.mul cV))) bIr
    refine MemLp.ae_eq (ae_of_all _ ?_) hh
    intro w
    change Real.sqrt (a w*V w)*(Real.sqrt (M (w.1,w.2.1)))⁻¹=Real.sqrt (a w*(V w/M (w.1,w.2.1)))
    rw [← mul_div_assoc,Real.sqrt_div (mul_pos ((d w.1).pa _) ((d w.1).pV _)).le,div_eq_mul_inv]
  let ax := fun w : ℝ × (ℝ × ℝ) => deriv (d w.1).a w.2.1
  let ηy := fun w : ℝ × (ℝ × ℝ) => deriv (d w.1).eta w.2.2
  let Vy := fun w : ℝ × (ℝ × ℝ) => partialY (d w.1).V w.2
  let ρy := fun w : ℝ × (ℝ × ℝ) => partialY (d w.1).rho w.2
  have cax : ContinuousOn ax R := by
    have hh := continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1
    exact (hh.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hw => ⟨hw.1,mem_univ _⟩)).congr (fun _ _ => fderiv_apply_one_eq_deriv.symm)
  have cηy : ContinuousOn ηy R := by
    have hh := continuousOn_spatial_fderiv hT (hd.factor.of_le (by simp)) 1
    exact (hh.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun _ hw => ⟨hw.1,mem_univ _⟩)).congr (fun _ _ => fderiv_apply_one_eq_deriv.symm)
  have cVy : ContinuousOn Vy R := (continuousOn_spatial_fderiv hT (hd.variance.of_le (by simp)) (0,1)).mono hs
  have cρy : ContinuousOn ρy R :=
    (continuousOn_spatial_fderiv hT (hd.correlation.of_le (by simp)) (0,1)).mono hs
  have cK : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => (d w.1).entropyMixedSource w.2) R :=
    ((cρ.mul cηy).add (cη.mul cρy)).add (((cρ.mul cη).div_const 2).mul
      (cVy.div cV (fun w _ => ((d w.1).pV w.2).ne')))
  have cD : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      (d w.1).b w.2.2/η w-ηy w) R :=
    ((hd.drift.continuousOn.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun _ hw => ⟨hw.1,mem_univ _⟩)).div cη (fun w _ => ((d w.1).peta w.2.2).ne')).sub cηy
  have cSp : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => S (w.1,w.2.1)) R :=
    cS.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ hw => ⟨hw.1,hw.2.1⟩)
  have cc : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => PeriodicFisherDensity.entropyScalar d S (w.1,w.2.1)) R :=
    (cSp.add (cax.div ca (fun w _ => ((d w.1).pa w.2.1).ne'))).add continuousOn_const
  have bL : MemLp (fun w => Vx w/V w-n (w.1,w.2.1)) ∞ μ := by
    have h := (cB _ (cVx.div cV (fun w _ => ((d w.1).pV w.2).ne'))).sub bn
    exact h
  have bwInv : MemLp (fun w : ℝ × (ℝ × ℝ) => ((V w/M (w.1,w.2.1))⁻¹-1)) ∞ μ := by
    have hh := (prodB _ _ (cB _ vInv) bM).sub (memLp_const (1:ℝ))
    refine MemLp.ae_eq (ae_of_all _ ?_) hh
    intro w
    change (V w)⁻¹*M (w.1,w.2.1)-1=(V w/M (w.1,w.2.1))⁻¹-1
    rw [inv_div,div_eq_mul_inv,mul_comm (V w)⁻¹]
  have rL := p.root_L2
  have imr := p.root_price_multiplier_memLp_two mLog q₁ hmLog bq
  have iSr := (cB _ cSp).fun_mul (r := 2) rL
  have inr := bn.fun_mul (r := 2) rL
  have iA : MemLp (p.entropyPriceField d M S mLog n) 2 μ := by
    have hh := bσ.fun_mul (r := 2) ((p.rootPrice_L2.const_mul 2).sub ((iSr.add imr).sub inr))
    refine MemLp.ae_eq (ae_of_all _ ?_) hh
    intro w
    simp only [PeriodicFisherDensity.entropyPriceField,Pi.add_apply,Pi.sub_apply]
    ring
  have iB : MemLp (p.entropyFactorField d) 2 μ := by
    have hh := (cB _ cη).fun_mul (r := 2) p.rootFactor_L2 |>.const_mul 2
    refine MemLp.ae_eq (ae_of_all _ ?_) hh
    intro w
    unfold PeriodicFisherDensity.entropyFactorField η
    ring
  have iF : MemLp (p.entropyPriceSource d M S n) 2 μ := by
    have bF := ((cB _ cK).neg.sub ((prodB _ _ bσ bL).const_mul (1/2))).add
      ((prodB _ _ (prodB _ _ bσ (cB _ cc)) bwInv).const_mul (1/2))
    have hh := bF.fun_mul (r := 2) rL
    refine MemLp.ae_eq (ae_of_all _ ?_) hh
    intro w
    simp only [PeriodicFisherDensity.entropyPriceSource,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  have iZ : MemLp (p.entropyFactorSource d) 2 μ := by
    refine MemLp.ae_eq (ae_of_all _ ?_) ((cB _ cD).fun_mul (r := 2) rL)
    intro w
    unfold PeriodicFisherDensity.entropyFactorSource η ηy
    ring
  have iσ : MemLp (fun w => (σ w)⁻¹) ∞ μ := by
    have Msqrt : MemLp (fun w : ℝ × (ℝ × ℝ) => Real.sqrt (M (w.1,w.2.1))) ∞ μ :=
      PeriodicFisherDensity.memLp_top_price_lift
        (Real.continuous_sqrt.comp_aestronglyMeasurable MMeas) (Real.sqrt v₁)
        (hM.mono (fun tx h => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt h.2))
    have inv : MemLp (fun w => (Real.sqrt (a w*V w))⁻¹) ∞ μ :=
      cB _ ((Real.continuous_sqrt.comp_continuousOn (ca.mul cV)).inv₀
        (fun w _ => (Real.sqrt_pos.mpr (mul_pos ((d w.1).pa _) ((d w.1).pV _))).ne'))
    refine (prodB _ _ Msqrt inv).ae_eq ?_
    exact ae_of_all _ fun w => by
      change Real.sqrt (M (w.1,w.2.1))*(Real.sqrt (a w*V w))⁻¹ =
        (Real.sqrt (a w*(V w/M (w.1,w.2.1))))⁻¹
      rw [← mul_div_assoc,Real.sqrt_div (mul_pos ((d w.1).pa _) ((d w.1).pV _)).le,
        inv_div,div_eq_mul_inv]
  exact ⟨hP,hC,hH,hD,hW,hMpos,bσ,iA,iB,iF,iZ,hmLog,nL,hmom.mono (fun _ h => h.2),iσ⟩

end LSV.PeriodicFisherDensity
