/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyCalibratedDrift
import LSV.StrongExistence.EnergyEntropyFromDivergence

/-! The coercive current and logarithmic entropy identity for the
calibrated periodic energy solution. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- A physical representative of a probability law on the normalized
torus has unit mass in the physical cell. -/
theorem torus_density_integral_eq_one {Lx Ly : ℝ} (p : ℝ × ℝ → ℝ)
    (hp : AEMeasurable p (rectangleMeasure Lx Ly)) (hn : 0 ≤ᵐ[rectangleMeasure Lx Ly] p)
    (law : ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (hμ : (law : Measure _) = ((rectangleMeasure Lx Ly).withDensity
      (fun z => ENNReal.ofReal (p z))).map (normalizedTorusPoint Lx Ly)) :
    (∫ z, p z ∂rectangleMeasure Lx Ly)=1 := by
  let f : C(UnitAddTorus (Fin 2),ℝ) := ContinuousMap.const _ 1
  have H := torus_density_moment p hp hn (law : Measure _) hμ (fun _ => 1) f (fun _ => rfl)
  have hmass : (law : Measure (UnitAddTorus (Fin 2))).real univ=1 := by simp [Measure.real]
  simpa only [f,ContinuousMap.const_apply,physicalPair,mul_one,integral_const,hmass,one_smul] using H.symm

set_option maxHeartbeats 650000 in
/-- The calibrated energy solution satisfies (15.40) and (15.41)
with its own conditional variance and the fields of (15.39). The
scalar marginal bounds and weak logarithmic derivative are supplied
by scalar closure and the Sobolev quotient. -/
theorem CalibratedDensityFields.energy_entropy_balance
    {T Lx Ly : ℝ} (p : CalibratedDensityFields) (d : ℝ → PeriodicLSVCoefficients)
    (M m : ℝ × ℝ → ℝ) (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T)
    {a₀ v₀ v₁ η₀ ρstar B : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hv₁ : 0 < v₁)
    (hη₀ : 0 < η₀) (hρstar : ρstar < 1)
    (hEll : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly,
      a₀ ≤ (d w.1).a w.2.1 ∧ v₀ ≤ (d w.1).V w.2 ∧ η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar)
    (hM : AEStronglyMeasurable M (activePriceMeasure T Lx))
    (hMB : ∀ᵐ tx ∂activePriceMeasure T Lx, M tx ∈ Icc v₀ v₁)
    (hDM : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => M (t,x)*m (t,x)))
    (hm : MemLp m 2 (activePriceMeasure T Lx))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, 0<p.scalarMarginal Ly tx ∧ p.scalarMarginal Ly tx≤B)
    (hmp : MemLp (fun w => m (w.1,w.2.1)*p.density w) 2 (activeRectMeasure T Lx Ly))
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hX : MemLp p.priceDerivative 2 (activeRectMeasure T Lx Ly))
    (hY : MemLp p.factorDerivative 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (n₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (hw : TestsPeriodicForward T Lx Ly p.density p₀
      (periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d)))
    (law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl : ContinuousOn law (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p.density (t,z)))).map (normalizedTorusPoint Lx Ly))
    (h₀ : (law 0 : Measure _) =
      ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly)) :
    let Q := energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative
    let Dx := energyPriceDrift d M m
    let Dy := energyFactorDrift d
    let Jx := fun w => p.priceFluxDerivative d M m w+p.priceFlux d M w+2*p.mixedFluxDerivative d M w
    let Jy := fun w => p.factorFluxDerivative d w-2*p.driftFlux d w
    MemLp Jx 2 (activeRectMeasure T Lx Ly) ∧ MemLp Jy 2 (activeRectMeasure T Lx Ly) ∧
    TestsRealDivergenceFrom T Lx Ly p.density Jx Jy p₀ ∧
    ∃ U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)),
      ContinuousOn U (Icc 0 T) ∧ (∀ᵐ z ∂rectangleMeasure Lx Ly, U 0 z=p₀ z) ∧
      (∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p.density (t,z)) ∧
      Integrable (fun w => (p.priceDerivative w^2+p.factorDerivative w^2)/p.density w)
        (activeRectMeasure T Lx Ly) ∧
      Integrable (fun w => Q w/p.density w) (activeRectMeasure T Lx Ly) ∧
      Integrable (fun w => Dx w*p.priceDerivative w) (activeRectMeasure T Lx Ly) ∧
      Integrable (fun w => Dy w*p.factorDerivative w) (activeRectMeasure T Lx Ly) ∧
      ∀ t ∈ Icc 0 T,
        (∫ z, U t z*Real.log (U t z) ∂rectangleMeasure Lx Ly)-
          (∫ z, p₀ z*Real.log (p₀ z) ∂rectangleMeasure Lx Ly) =
            -(∫ w, Q w/p.density w+Dx w*p.priceDerivative w+Dy w*p.factorDerivative w
              ∂activeRectMeasure t Lx Ly) := by
  intro Q Dx Dy Jx Jy
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  have hM₀ := hMB.mono (fun _ h => h.1)
  have hM' := e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hMB)
  obtain ⟨dwX,dwY,dwZ,dr,pF,_,_,pDx,pCy,pHy⟩ :=
    p.calibratedFluxDerivatives d M m hT hx hy perX perY hd hv₀ hM hM₀ hDM
      hwx hwy (by norm_num) hp hX hY hmp
  have idr := dr.integrable (by norm_num)
  have iJx : MemLp Jx 2 (activeRectMeasure T Lx Ly) := (pDx.add pF).add (pCy.const_mul 2)
  have iJy : MemLp Jy 2 (activeRectMeasure T Lx Ly) := pHy.sub (dr.const_mul 2)
  have eq := hw.to_real_divergence_from hx hy p.density (p.priceFlux d M) (p.priceFluxDerivative d M m)
    (p.mixedFlux d M) (p.mixedFluxDerivative d M) (p.factorFlux d) (p.factorFluxDerivative d) (p.driftFlux d)
    p₀ (hp.integrable (by norm_num)) (i₀.integrable (by norm_num)) np n₀ dwX dwY dwZ idr
    law hl hμ h₀
  obtain ⟨hA,hC,hE,dxm,dym,D,hD⟩ := calibrated_energy_coefficient_bounds d M m hT hv₀ hd
    hM hM₀ hm.aestronglyMeasurable
  obtain ⟨iQ,κ,L,hκ,hQ⟩ := calibrated_energy_quadratic_bounds d M p.priceDerivative p.factorDerivative
    ha₀ hv₀ hv₁ hη₀ hρstar hM' hEll hA hC hE hX hY
  let u := fun w : (ℝ × ℝ) × ℝ => p.density (w.1.1,(w.1.2,w.2))
  have di (Z : ℝ × (ℝ × ℝ) → ℝ) (mZ : AEStronglyMeasurable Z (activeRectMeasure T Lx Ly))
      (hbZ : ∀ᵐ w ∂activeRectMeasure T Lx Ly, |Z w|≤D*(1+|m (w.1,w.2.1)|)) :
      Integrable (fun w => Z w^2*p.density w) (activeRectMeasure T Lx Ly) := by
    let f := fun w : (ℝ × ℝ) × ℝ => Z (w.1.1,(w.1.2,w.2))
    have h := conditional_energy_drift_squared_integrable (activePriceMeasure T Lx) ν u f
      (p.scalarMarginal Ly) m B D (hp.comp_measurePreserving e) hm (e.quasiMeasurePreserving.ae np)
      (mZ.comp_quasiMeasurePreserving e.quasiMeasurePreserving)
      (hq.mono (fun _ h => ⟨h.2,rfl⟩)) (e.quasiMeasurePreserving.ae hbZ)
    exact e.symm.integrable_comp_of_integrable h
  have nz : (∫ z, p₀ z ∂rectangleMeasure Lx Ly)=1 :=
    torus_density_integral_eq_one p₀ i₀.aemeasurable n₀ (law 0) h₀
  have mass : ∀ᵐ t ∂activeTimeMeasure T, (∫ z, p.density (t,z) ∂rectangleMeasure Lx Ly)=
      ∫ z, p₀ z ∂rectangleMeasure Lx Ly := by
    rw [nz]
    filter_upwards [hμ,hp.aestronglyMeasurable.prodMk_left,Measure.ae_ae_of_ae_prod np] with t ht ht' hn
    exact torus_density_integral_eq_one _ ht'.aemeasurable hn (law t) ht
  have pair : ∀ᵐ w ∂activeRectMeasure T Lx Ly,
      (p.priceDerivative w*Jx w+p.factorDerivative w*Jy w)/2 =
        Q w+p.density w*(Dx w*p.priceDerivative w+Dy w*p.factorDerivative w) := by
    refine ae_of_all _ (fun w => ?_)
    obtain ⟨eu,ev⟩ := p.energy_current_eq d M m w
    dsimp only [Jx,Jy,Dx,Dy,Q,energyDiffusionQuadratic]
    rw [eu,ev]
    ring
  refine ⟨iJx,iJy,eq,?_⟩
  exact periodic_energy_entropy_of_divergence hT hx hy p.density p.priceDerivative p.factorDerivative
    Jx Jy Q Dx Dy p₀ hp i₀ np n₀ mass hX hY iJx iJy hwx hwy eq iQ hκ hQ
    dxm.aemeasurable dym.aemeasurable (di Dx dxm (hD.mono (fun _ h => h.1)))
    (di Dy dym (hD.mono (fun _ h => h.2))) pair

end LSV
