/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedEntropyMoments
import LSV.StrongExistence.PeriodicCalibratedCurrentPairing
import LSV.StrongExistence.ClassicalCylinderRegularity
import LSV.StrongExistence.WeakRelativeEntropyBalance

/-! The weak calibrated fluxes and their spatial derivatives are all
evaluated on the same density and conditional moment. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV

/-- A density and its two spatial derivative fields. Weak derivative
identities are proved or supplied separately for these representatives. -/
structure CalibratedDensityFields where
  density : ℝ × (ℝ × ℝ) → ℝ
  priceDerivative : ℝ × (ℝ × ℝ) → ℝ
  factorDerivative : ℝ × (ℝ × ℝ) → ℝ

namespace CalibratedDensityFields

variable (p : CalibratedDensityFields)

def priceFlux (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  ((d w.1).a w.2.1*(d w.1).V w.2)*p.density w/M (w.1,w.2.1)

def mixedFlux (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (Real.sqrt (M (w.1,w.2.1)))⁻¹*((d w.1).classicalMixedKernel w.2*p.density w)

def factorFlux (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  ((d w.1).eta w.2.2)^2*p.density w

def driftFlux (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (d w.1).b w.2.2*p.density w

def priceFluxDerivative (d : ℝ → PeriodicLSVCoefficients) (M mLog : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := fun z : ℝ × ℝ => (d w.1).a z.1*(d w.1).V z
  ((partialX f w.2-f w.2*mLog (w.1,w.2.1))*p.density w+f w.2*p.priceDerivative w)/M (w.1,w.2.1)

def mixedFluxDerivative (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := (d w.1).classicalMixedKernel
  (Real.sqrt (M (w.1,w.2.1)))⁻¹*(partialY f w.2*p.density w+f w.2*p.factorDerivative w)

def factorFluxDerivative (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := fun z : ℝ × ℝ => ((d w.1).eta z.2)^2
  partialY f w.2*p.density w+f w.2*p.factorDerivative w

end CalibratedDensityFields

namespace PeriodicFisherDensity

variable {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)

def calibratedFields : CalibratedDensityFields :=
  ⟨p.density, p.priceDerivative, p.factorDerivative⟩

def priceFlux (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  ((d w.1).a w.2.1*(d w.1).V w.2)*p.density w/M (w.1,w.2.1)

def mixedFlux (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (Real.sqrt (M (w.1,w.2.1)))⁻¹*((d w.1).classicalMixedKernel w.2*p.density w)

def factorFlux (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  ((d w.1).eta w.2.2)^2*p.density w

def driftFlux (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (d w.1).b w.2.2*p.density w

def priceFluxDerivative (d : ℝ → PeriodicLSVCoefficients) (M mLog : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := fun z : ℝ × ℝ => (d w.1).a z.1*(d w.1).V z
  ((partialX f w.2-f w.2*mLog (w.1,w.2.1))*p.density w+f w.2*p.priceDerivative w)/M (w.1,w.2.1)

def mixedFluxDerivative (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := (d w.1).classicalMixedKernel
  (Real.sqrt (M (w.1,w.2.1)))⁻¹*(partialY f w.2*p.density w+f w.2*p.factorDerivative w)

def factorFluxDerivative (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let f := fun z : ℝ × ℝ => ((d w.1).eta z.2)^2
  partialY f w.2*p.density w+f w.2*p.factorDerivative w

def priceCurrent (d : ℝ → PeriodicLSVCoefficients) (M mLog : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (p.priceFluxDerivative d M mLog w+p.priceFlux d M w)/2+p.mixedFluxDerivative d M w

def factorCurrent (d : ℝ → PeriodicLSVCoefficients) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  p.factorFluxDerivative d w/2-p.driftFlux d w

def forwardFluxes (d : ℝ → PeriodicLSVCoefficients) (M : ℝ × ℝ → ℝ) :
    Fin 6 → ℝ × (ℝ × ℝ) → ℝ :=
  periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d)

/-- A time-price field lifted to the cylinder retains its essential
bound. The factor coordinate leaves the original measure unchanged. -/
theorem memLp_top_price_lift {T Lx Ly : ℝ} {F : ℝ × ℝ → ℝ}
    (h : AEStronglyMeasurable F (activePriceMeasure T Lx)) (B : ℝ)
    (hB : ∀ᵐ w ∂activePriceMeasure T Lx, ‖F w‖≤B) :
    MemLp (fun w : ℝ × (ℝ × ℝ) => F (w.1,w.2.1)) ∞ (activeRectMeasure T Lx Ly) := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have h' : MemLp (fun w : (ℝ × ℝ) × ℝ => F w.1) ∞ (activeJointMeasure T Lx Ly) :=
    memLp_top_of_bound h.comp_fst B (Measure.quasiMeasurePreserving_fst.ae hB)
  exact h'.comp_measurePreserving e.symm

end PeriodicFisherDensity

open PeriodicFisherDensity (memLp_top_price_lift)

namespace CalibratedDensityFields

set_option maxHeartbeats 800000 in
/-- The spatial calibrated flux derivatives and their integrability
in the same (L^r) class as the density, gradients, and logarithmic
moment derivative times the density. -/
theorem calibratedFluxDerivatives {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (M mLog : ℝ × ℝ → ℝ)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) {m : ℝ} (hm : 0 < m)
    (hM : AEStronglyMeasurable M (activePriceMeasure T Lx))
    (hmM : ∀ᵐ tx ∂activePriceMeasure T Lx, m≤M tx)
    (hDM : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => M (t,x)*mLog (t,x)))
    (hpx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hpy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hp : MemLp p.density r (activeRectMeasure T Lx Ly))
    (hX : MemLp p.priceDerivative r (activeRectMeasure T Lx Ly))
    (hY : MemLp p.factorDerivative r (activeRectMeasure T Lx Ly))
    (hLog : MemLp (fun w => mLog (w.1,w.2.1)*p.density w) r (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d M) (p.priceFluxDerivative d M mLog) (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d M) (p.mixedFluxDerivative d M) (0,1) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.factorFlux d) (p.factorFluxDerivative d) (0,1) ∧
    MemLp (p.driftFlux d) r (activeRectMeasure T Lx Ly) ∧
    MemLp (p.priceFlux d M) r (activeRectMeasure T Lx Ly) ∧
    MemLp (p.mixedFlux d M) r (activeRectMeasure T Lx Ly) ∧
    MemLp (p.factorFlux d) r (activeRectMeasure T Lx Ly) ∧
    MemLp (p.priceFluxDerivative d M mLog) r (activeRectMeasure T Lx Ly) ∧
    MemLp (p.mixedFluxDerivative d M) r (activeRectMeasure T Lx Ly) ∧
    MemLp (p.factorFluxDerivative d) r (activeRectMeasure T Lx Ly) := by
  let μ := activeRectMeasure T Lx Ly
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let A := fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1*(d w.1).V w.2
  let Ax := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => A (w.1,z)) w.2
  let K := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalMixedKernel w.2
  let Ky := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => K (w.1,z)) w.2
  let H := fun w : ℝ × (ℝ × ℝ) => ((d w.1).eta w.2.2)^2
  let Hy := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => H (w.1,z)) w.2
  let D := fun w : ℝ × (ℝ × ℝ) => (d w.1).b w.2.2
  let I := fun w : ℝ × (ℝ × ℝ) => (M (w.1,w.2.1))⁻¹
  let Iroot := fun w : ℝ × (ℝ × ℝ) => (Real.sqrt (M (w.1,w.2.1)))⁻¹
  have sub : S ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have ha : ContDiffOn ℝ ∞ A (Icc 0 T ×ˢ univ) :=
    (hd.price.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun w hw' => ⟨hw'.1,mem_univ _⟩)).mul hd.variance
  have hk : ContDiffOn ℝ ∞ K (Icc 0 T ×ˢ univ) := hd.mixedKernel
  have hh : ContDiffOn ℝ ∞ H (Icc 0 T ×ˢ univ) :=
    (hd.factor.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw' => ⟨hw'.1,mem_univ _⟩)).pow 2
  have cd : ContinuousOn D S :=
    hd.drift.continuousOn.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun w hw' => ⟨hw'.1,mem_univ _⟩)
  have bA : MemLp A ∞ μ := memLp_top_of_continuousOn_cylinder (ha.continuousOn.mono sub)
  have bAx : MemLp Ax ∞ μ := memLp_top_of_continuousOn_cylinder
    ((continuousOn_spatial_fderiv hT (ha.of_le (by simp)) (1,0)).mono sub)
  have bK : MemLp K ∞ μ := memLp_top_of_continuousOn_cylinder (hk.continuousOn.mono sub)
  have bKy : MemLp Ky ∞ μ := memLp_top_of_continuousOn_cylinder
    ((continuousOn_spatial_fderiv hT (hk.of_le (by simp)) (0,1)).mono sub)
  have bH : MemLp H ∞ μ := memLp_top_of_continuousOn_cylinder (hh.continuousOn.mono sub)
  have bHy : MemLp Hy ∞ μ := memLp_top_of_continuousOn_cylinder
    ((continuousOn_spatial_fderiv hT (hh.of_le (by simp)) (0,1)).mono sub)
  have bD : MemLp D ∞ μ := memLp_top_of_continuousOn_cylinder cd
  have bI : MemLp I ∞ μ := memLp_top_price_lift
    hM.aemeasurable.inv.aestronglyMeasurable m⁻¹
      (hmM.mono (fun w hw' => by
        change ‖(M w)⁻¹‖ ≤ m⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans hw'))]
        exact inv_anti₀ hm hw'))
  have bIr : MemLp Iroot ∞ μ := memLp_top_price_lift
    (Real.continuous_sqrt.comp_aestronglyMeasurable hM).aemeasurable.inv.aestronglyMeasurable
      (Real.sqrt m)⁻¹ (hmM.mono (fun w hw' => by
        change ‖(Real.sqrt (M w))⁻¹‖ ≤ (Real.sqrt m)⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hw')))
  have bi (f g : ℝ × (ℝ × ℝ) → ℝ) (hf : MemLp f ∞ μ) (hg : MemLp g r μ) :
      MemLp (fun w => f w*g w) r μ := hf.mul hg
  have ia : MemLp (p.priceFlux d M) r μ := by
    convert bi I _ bI (bi A _ bA hp) using 1
    funext w
    dsimp only [priceFlux,I,A]
    ring
  have ik : MemLp (p.mixedFlux d M) r μ := bi Iroot _ bIr (bi K _ bK hp)
  have ih : MemLp (p.factorFlux d) r μ := bi H _ bH hp
  have idr : MemLp (p.driftFlux d) r μ := bi D _ bD hp
  have ix : MemLp (p.priceFluxDerivative d M mLog) r μ := by
    have hh' := bi I _ bI (((bi Ax _ bAx hp).sub (bi A _ bA hLog)).add (bi A _ bA hX))
    convert hh' using 1
    funext w
    dsimp only [priceFluxDerivative,I,A,Ax,Pi.add_apply,Pi.sub_apply]
    ring
  have iy : MemLp (p.mixedFluxDerivative d M) r μ :=
    bi Iroot _ bIr ((bi Ky _ bKy hp).add (bi K _ bK hY))
  have iz : MemLp (p.factorFluxDerivative d) r μ :=
    (bi Hy _ bHy hp).add (bi H _ bH hY)
  have wa : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d M)
      (p.priceFluxDerivative d M mLog) (1,0) := by
    refine periodic_price_weak_flux_derivative hx hy hm A Ax _ _ M mLog ?_ hpx hDM hmM (ia.integrable hr) (ix.integrable hr)
    intro t ht y
    have ca : ContDiff ℝ ∞ (fun z => A (t,z)) :=
      ((d t).sa.comp contDiff_fst).mul (d t).sV
    have pa : PeriodicXY (fun z => A (t,z)) Lx Ly := by
      rw [← perX t ht,← perY t ht]
      exact (periodic_liftX _ _ _ (d t).per_a).mul (d t).per_V
    exact ⟨(ca.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const),pa.1 y,
      (fun x => smooth_slice_derivative_x _ ca x y)⟩
  have wk : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d M) (p.mixedFluxDerivative d M) (0,1) := by
    refine periodic_factor_weak_flux_derivative hx hy K Ky _ _ (fun tx => (Real.sqrt (M tx))⁻¹)
      ?_ hpy (ik.integrable hr) (iy.integrable hr)
    intro t ht x
    obtain ⟨cK,pK⟩ := (d t).classicalMixedKernel_regular
    have ck : ContDiff ℝ 1 (fun z => K (t,z)) := cK.of_le (by norm_num)
    have pk : PeriodicXY (fun z => K (t,z)) Lx Ly := by
      rw [← perX t ht,← perY t ht]
      exact pK
    exact ⟨ck.comp (contDiff_const.prodMk contDiff_id),pk.2 x,
      (fun y => hasDerivAt_partialY_slice_of_contDiff_one _ ck x y)⟩
  have wf : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.factorFlux d) (p.factorFluxDerivative d) (0,1) := by
    change HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => H w*p.density w)
      (fun w => Hy w*p.density w+H w*p.factorDerivative w) (0,1)
    change MemLp (fun w => H w*p.density w) r (activeRectMeasure T Lx Ly) at ih
    change MemLp (fun w => Hy w*p.density w+H w*p.factorDerivative w) r
      (activeRectMeasure T Lx Ly) at iz
    have hh' := periodic_factor_weak_flux_derivative hx hy H Hy _ _ (fun _ => 1)
      ?_ hpy (by simpa only [one_mul] using ih.integrable hr) (by simpa only [one_mul] using iz.integrable hr)
    · simpa only [one_mul] using hh'
    · intro t ht x
      have cc : ContDiff ℝ ∞ (fun z => H (t,z)) := ((d t).seta.comp contDiff_snd).pow 2
      have ph : PeriodicXY (fun z => H (t,z)) Lx Ly := by
        rw [← perX t ht,← perY t ht]
        exact (periodic_liftY _ _ _ (d t).per_eta).map (fun r => r^2)
      exact ⟨(cc.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),ph.2 x,
        (fun y => smooth_slice_derivative_y _ cc x y)⟩
  exact ⟨wa,wk,wf,idr,ia,ik,ih,ix,iy,iz⟩

end CalibratedDensityFields

namespace PeriodicFisherDensity

variable {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)

set_option maxHeartbeats 800000 in
/-- The spatial weak derivatives of all three calibrated fluxes. The
square-root Fisher bounds make the current containing the unbounded
logarithmic moment derivative integrable against the original density. -/
theorem calibratedFluxDerivatives
    (d : ℝ → PeriodicLSVCoefficients) (M mLog : ℝ × ℝ → ℝ)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) {m Q : ℝ} (hm : 0 < m)
    (hM : AEStronglyMeasurable M (activePriceMeasure T Lx))
    (hmM : ∀ᵐ tx ∂activePriceMeasure T Lx, m≤M tx)
    (hDM : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => M (t,x)*mLog (t,x)))
    (hmLog : MemLp mLog 2 (activePriceMeasure T Lx))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, CommonMarginal.priceMarginalDensity Ly p.density tx.1 tx.2≤Q) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d M) (p.priceFluxDerivative d M mLog) (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d M) (p.mixedFluxDerivative d M) (0,1) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.factorFlux d) (p.factorFluxDerivative d) (0,1) ∧
    Integrable (p.driftFlux d) (activeRectMeasure T Lx Ly) ∧
    ∀ j, Integrable (p.forwardFluxes d M j) (activeRectMeasure T Lx Ly) := by
  obtain ⟨hpx,hpy,_⟩ := p.density_gradients hx hy
  have hLog : Integrable (fun w => mLog (w.1,w.2.1)*p.density w) (activeRectMeasure T Lx Ly) := by
    have hh := (p.root_price_multiplier_memLp_two mLog Q hmLog hq).integrable_mul p.root_L2
    exact hh.congr (p.nonnegative.mono (fun w hw' => by
      change (mLog (w.1,w.2.1)*p.root w)*p.root w=mLog (w.1,w.2.1)*p.density w
      rw [mul_assoc,← pow_two,root,Real.sq_sqrt hw']))
  obtain ⟨wa,wk,wf,idr,ia,ik,ih,_⟩ := p.calibratedFields.calibratedFluxDerivatives d M mLog
    hT hx hy perX perY hd hm hM hmM hDM hpx hpy le_rfl
    (memLp_one_iff_integrable.2 hpx.1) (memLp_one_iff_integrable.2 hpx.2.1)
    (memLp_one_iff_integrable.2 hpy.2.1) (memLp_one_iff_integrable.2 hLog)
  refine ⟨wa,wk,wf,idr.integrable le_rfl,?_⟩
  intro j
  fin_cases j
  · exact integrable_zero _ _ _
  · exact ((ia.integrable le_rfl).div_const 2).neg
  · exact idr.integrable le_rfl
  · exact (ia.integrable le_rfl).div_const 2
  · exact ik.integrable le_rfl
  · exact (ih.integrable le_rfl).div_const 2

end PeriodicFisherDensity

end LSV
