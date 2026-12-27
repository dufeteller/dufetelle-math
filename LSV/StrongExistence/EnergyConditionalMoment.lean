/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedEntropyCurrents

/-! Conditional moment and square-integrable calibrated currents for
the periodic energy class. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff

noncomputable section

namespace LSV.CalibratedDensityFields

variable {T Lx Ly : ℝ} (p : CalibratedDensityFields)

/-- The weak density's own scalar marginal. -/
def scalarMarginal (Ly : ℝ) (tx : ℝ × ℝ) : ℝ :=
  priceMarginalDensity Ly p.density tx.1 tx.2

/-- The conditional variance computed from the weak density and its own
marginal. -/
def conditionalVariance (Ly : ℝ) (d : ℝ → PeriodicLSVCoefficients) (tx : ℝ × ℝ) : ℝ :=
  (∫ y in Icc 0 Ly, (d tx.1).V (tx.2,y)*p.density (tx.1,(tx.2,y)))/p.scalarMarginal Ly tx

/-- H¹ control of the density gives the logarithmic derivative of its
own conditional moment in L². The scalar price representative supplies
only the derivative and positive bounds of the same marginal. -/
theorem conditionalVariance_log_derivative
    (d : ℝ → PeriodicLSVCoefficients) (Q Qx : ℝ × ℝ → ℝ)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly) (hd : SmoothPeriodicCoefficientFamily d T)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx)
    {v₀ v₁ q₀ B : ℝ} (hv₀ : 0 < v₀) (hq₀ : 0 < q₀)
    (hV : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hpx : MemLp p.priceDerivative 2 (activeRectMeasure T Lx Ly))
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hn : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (hQ : AEStronglyMeasurable Q (activePriceMeasure T Lx))
    (hQx : AEStronglyMeasurable Qx (activePriceMeasure T Lx))
    (hwQ : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => Q (t,x)) (fun x => Qx (t,x)))
    (hb : ∀ᵐ tx ∂activePriceMeasure T Lx, q₀ ≤ Q tx ∧ |Qx tx/Q tx| ≤ B)
    (hq : p.scalarMarginal Ly =ᵐ[activePriceMeasure T Lx] Q) :
    let M := p.conditionalVariance Ly d
    AEStronglyMeasurable M (activePriceMeasure T Lx) ∧
    (∀ᵐ tx ∂activePriceMeasure T Lx, M tx ∈ Icc v₀ v₁) ∧
    ∃ m : ℝ × ℝ → ℝ, MemLp m 2 (activePriceMeasure T Lx) ∧
      ∀ᵐ t ∂activeTimeMeasure T,
        HasPeriodicIntervalWeakDerivative Lx (fun x => M (t,x)) (fun x => M (t,x)*m (t,x)) ∧
        HasPeriodicIntervalWeakDerivative Lx (fun x => Real.log (M (t,x))) (fun x => m (t,x)) := by
  intro M
  let v : ℝ × (ℝ × ℝ) → ℝ := fun w => (d w.1).V w.2
  let Vx : ℝ × (ℝ × ℝ) → ℝ := fun w => partialX (d w.1).V w.2
  let N := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))
  let Nx := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly,
    v (tx.1,(tx.2,y))*p.priceDerivative (tx.1,(tx.2,y))+Vx (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))
  let M' := fun tx => N tx/Q tx
  let D := fun tx => Nx tx/Q tx-M' tx*(Qx tx/Q tx)
  let m := fun tx => D tx/M' tx
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have ss : S ⊆ Icc (0:ℝ) T ×ˢ (univ : Set (ℝ × ℝ)) :=
    fun w hw => ⟨hw.1,mem_univ _⟩
  have vBound : MemLp v ∞ (activeRectMeasure T Lx Ly) :=
    memLp_top_of_continuousOn_cylinder (hd.variance.continuousOn.mono ss)
  have vxBound : MemLp Vx ∞ (activeRectMeasure T Lx Ly) :=
    memLp_top_of_continuousOn_cylinder
      ((continuousOn_spatial_fderiv hT (hd.variance.of_le (by simp)) (1,0)).mono ss)
  have hvjet : ∀ t ∈ Icc 0 T, ∀ y, ContDiff ℝ 1 (fun x => v (t,(x,y))) ∧
      Function.Periodic (fun x => v (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => v (t,(z,y))) (Vx (t,(x,y))) x := by
    intro t ht y
    refine ⟨((d t).sV.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const),?_,?_⟩
    · rw [← perX t ht]
      exact (d t).per_V.1 y
    · exact fun x => smooth_slice_derivative_x _ (d t).sV x y
  obtain ⟨hN,hNx,hwN⟩ := periodic_variance_numerator_weak_memLp_two hx hy v Vx
    p.density p.priceDerivative hvjet vBound vxBound hp hpx hw
  have hM' := conditionalVarianceMoment_mem_Icc p.density v Q hq₀
    (hb.mono (fun _ hw => hw.1)) hq hV (hp.integrable (by norm_num)) hn
    ((vBound.mul (r := 2) hp).integrable (by norm_num))
  have hs : ∀ᵐ tx ∂activePriceMeasure T Lx, q₀ ≤ Q tx ∧ N tx/Q tx ∈ Icc v₀ v₁ ∧ |Qx tx/Q tx| ≤ B :=
    (hb.and hM').mono (fun _ hw => ⟨hw.1.1,hw.2,hw.1.2⟩)
  obtain ⟨hW,_,_,hm⟩ := periodic_entropy_moment_derivative hx hv₀ hq₀ N Nx Q Qx hNx hwN hwQ
    hN.aestronglyMeasurable hQ hQx hs
  have eM : M =ᵐ[activePriceMeasure T Lx] M' := hq.mono (fun tx h =>
    congrArg (fun q => N tx/q) h)
  refine ⟨(hN.aemeasurable.div hQ.aemeasurable).aestronglyMeasurable.congr eM.symm,
    (hM'.and eM).mono (fun _ h => h.2 ▸ h.1),m,hm,?_⟩
  filter_upwards [hW,Measure.ae_ae_of_ae_prod eM,Measure.ae_ae_of_ae_prod hM'] with t h₁ h₂ h₃
  have h₂' : (fun x => M' (t,x)) =ᵐ[volume.restrict (Icc 0 Lx)] fun x => M (t,x) :=
    h₂.mono (fun _ h => h.symm)
  have hD : (fun x => D (t,x)) =ᵐ[volume.restrict (Icc 0 Lx)] fun x => M (t,x)*m (t,x) := by
    filter_upwards [h₂,h₃] with x he hpos
    change D (t,x) = M (t,x)*(D (t,x)/M' (t,x))
    rw [he]
    have hn : M' (t,x) ≠ 0 := (hv₀.trans_le hpos.1).ne'
    field_simp [hn]
  exact ⟨h₁.1.congr h₂' hD,
    h₁.2.congr (h₂'.mono (fun _ h => congrArg Real.log h)) Filter.EventuallyEq.rfl⟩

end LSV.CalibratedDensityFields

namespace LSV.CalibratedDensityFields

/-- The conditional fibre bound in (15.38) makes the differentiated
calibrated currents square integrable. The currents here are twice
those in (15.42), in the convention of the divergence equation. -/
theorem calibrated_energy_currents {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (M m : ℝ × ℝ → ℝ)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) {v₀ Q P : ℝ} (hv₀ : 0 < v₀)
    (hM : AEStronglyMeasurable M (activePriceMeasure T Lx))
    (hM₀ : ∀ᵐ tx ∂activePriceMeasure T Lx, v₀ ≤ M tx)
    (hM₁ : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => M (t,x)*m (t,x)))
    (hm : MemLp m 2 (activePriceMeasure T Lx))
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hX : MemLp p.priceDerivative 2 (activeRectMeasure T Lx Ly))
    (hY : MemLp p.factorDerivative 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, 0<p.scalarMarginal Ly tx ∧ p.scalarMarginal Ly tx≤Q)
    (hπ : ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, (p.density (tx.1,(tx.2,y))/p.scalarMarginal Ly tx)^2)≤P^2) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d M) (p.priceFluxDerivative d M m) (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d M) (p.mixedFluxDerivative d M) (0,1) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.factorFlux d) (p.factorFluxDerivative d) (0,1) ∧
    Integrable (p.driftFlux d) (activeRectMeasure T Lx Ly) ∧
    MemLp (fun w => p.priceFluxDerivative d M m w+p.priceFlux d M w+2*p.mixedFluxDerivative d M w)
      2 (activeRectMeasure T Lx Ly) ∧
    MemLp (fun w => p.factorFluxDerivative d w-2*p.driftFlux d w) 2 (activeRectMeasure T Lx Ly) := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let u := fun w : (ℝ × ℝ) × ℝ => p.density (w.1.1,(w.1.2,w.2))
  have hu : MemLp u 2 ((activePriceMeasure T Lx).prod ν) := hp.comp_measurePreserving e
  have hud := memLp_conditional_density_price_product m (p.scalarMarginal Ly) u Q P hm hu hq hπ
  have hmp : MemLp (fun w => m (w.1,w.2.1)*p.density w) 2 (activeRectMeasure T Lx Ly) :=
    hud.comp_measurePreserving e.symm
  obtain ⟨hwP,hwC,hwH,hd₀,hP,_,_,hD,hE,hF⟩ :=
    p.calibratedFluxDerivatives d M m hT hx hy perX perY hd hv₀ hM hM₀ hM₁
      hwx hwy (by norm_num) hp hX hY hmp
  exact ⟨hwP,hwC,hwH,hd₀.integrable (by norm_num),
    (hD.add hP).add (hE.const_mul 2), hF.sub (hd₀.const_mul 2)⟩

end LSV.CalibratedDensityFields
