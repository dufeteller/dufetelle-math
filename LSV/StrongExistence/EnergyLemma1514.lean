/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyCalibratedEntropy
import LSV.StrongExistence.EnergyMarginalEndpoints
import LSV.StrongExistence.EnergyNegativeSobolev
import LSV.StrongExistence.SmoothPeriodicCylinderExtension

/-! The joint and conditional energy entropy identities with the
scalar solution of Lemma 13.4. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- The alternative in Remark 15.15: a weak logarithmic derivative
of the actual calibrated moment whose density product is in L². -/
def CalibratedDensityFields.HasEnergyMomentProduct (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (T Lx Ly : ℝ) : Prop :=
  ∃ m : ℝ × ℝ → ℝ, AEMeasurable m (activePriceMeasure T Lx) ∧
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => Real.log (p.conditionalVariance Ly d (t,x))) (fun x => m (t,x))) ∧
    MemLp (fun w => m (w.1,w.2.1)*p.density w) 2 (activeRectMeasure T Lx Ly)

set_option maxHeartbeats 650000 in
/-- Lemma 15.14 through scalar entropy subtraction, for data carrying
an input to the existing construction of Lemma 13.4. The solution, its
marginal, the conditional moment, the logarithmic derivative, and the
entropy identity are all conclusions. -/
theorem CalibratedDensityFields.lemma1514_of_scalarInput
    (S : SmoothPeriodicScalarInput) {Ly : ℝ} (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 S.T, (d t).Lx=S.L) (perY : ∀ t ∈ Icc 0 S.T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d S.T)
    (ha : ∀ t ∈ Icc 0 S.T, ∀ x, S.a (t,x)=(d t).a x)
    {a₀ a₁ v₀ v₁ η₀ ρstar P : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (hv₁ : 0 < v₁) (hη₀ : 0 < η₀) (hρstar : ρstar < 1)
    (haB : ∀ tx ∈ Icc 0 S.T ×ˢ Icc 0 S.L, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hV : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hC : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly,
      η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar)
    (hπ : (∀ᵐ tx ∂activePriceMeasure S.T S.L,
      (∫ y in Icc 0 Ly, (p.density (tx.1,(tx.2,y))/p.scalarMarginal Ly tx)^2)≤P^2) ∨
      p.HasEnergyMomentProduct d S.T S.L Ly)
    (hp : MemLp p.density 2 (activeRectMeasure S.T S.L Ly))
    (hX : MemLp p.priceDerivative 2 (activeRectMeasure S.T S.L Ly))
    (hY : MemLp p.factorDerivative 2 (activeRectMeasure S.T S.L Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative S.T S.L Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative S.T S.L Ly p.density p.factorDerivative (0,1))
    (np : 0 ≤ᵐ[activeRectMeasure S.T S.L Ly] p.density)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : MemLp p₀ 2 (rectangleMeasure S.L Ly))
    (n₀ : 0 ≤ᵐ[rectangleMeasure S.L Ly] p₀)
    (hq₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 S.L)] S.r)
    (hw : let M := p.conditionalVariance Ly d
      TestsPeriodicForward S.T S.L Ly p.density p₀
        (periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d)))
    (law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl : ContinuousOn law (Icc 0 S.T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure S.T,
      (law t : Measure _) = ((rectangleMeasure S.L Ly).withDensity
        (fun z => ENNReal.ofReal (p.density (t,z)))).map (normalizedTorusPoint S.L Ly))
    (h₀ : (law 0 : Measure _) =
      ((rectangleMeasure S.L Ly).withDensity (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint S.L Ly)) :
    let M := p.conditionalVariance Ly d
    let q := S.classicalDensity.jet 0
    p.scalarMarginal Ly =ᵐ[activePriceMeasure S.T S.L] q ∧
    ∃ m : ℝ × ℝ → ℝ, MemLp m 2 (activePriceMeasure S.T S.L) ∧
      (∀ᵐ t ∂activeTimeMeasure S.T,
        HasPeriodicIntervalWeakDerivative S.L (fun x => Real.log (M (t,x))) (fun x => m (t,x))) ∧
      let Jx := fun w => p.priceFluxDerivative d M m w+p.priceFlux d M w+2*p.mixedFluxDerivative d M w
      let Jy := fun w => p.factorFluxDerivative d w-2*p.driftFlux d w
      MemLp Jx 2 (activeRectMeasure S.T S.L Ly) ∧ MemLp Jy 2 (activeRectMeasure S.T S.L Ly) ∧
      TestsRealDivergenceFrom S.T S.L Ly p.density Jx Jy p₀ ∧
      HasPeriodicTimeDerivativeHminusOne S.T S.L Ly p.density p₀ ∧
      ∃ U : ℝ → Lp ℝ 2 ((cellMeasure S.L).prod (cellMeasure Ly)),
        ContinuousOn U (Icc 0 S.T) ∧ (∀ᵐ z ∂rectangleMeasure S.L Ly, U 0 z=p₀ z) ∧
        (∀ᵐ t ∂activeTimeMeasure S.T, ∀ᵐ z ∂rectangleMeasure S.L Ly, U t z=p.density (t,z)) ∧
        Integrable (fun w => (p.priceDerivative w^2+p.factorDerivative w^2)/p.density w)
          (activeRectMeasure S.T S.L Ly) ∧
        let F := fun w => energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative w/p.density w+
          energyPriceDrift d M m w*p.priceDerivative w+energyFactorDrift d w*p.factorDerivative w
        Integrable F (activeRectMeasure S.T S.L Ly) ∧
        Integrable (fun w => energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative w/p.density w)
          (activeRectMeasure S.T S.L Ly) ∧
        Integrable (fun w => energyPriceDrift d M m w*p.priceDerivative w) (activeRectMeasure S.T S.L Ly) ∧
        Integrable (fun w => energyFactorDrift d w*p.factorDerivative w) (activeRectMeasure S.T S.L Ly) ∧
        ∀ t ∈ Icc 0 S.T,
          ((∫ z, U t z*Real.log (U t z) ∂rectangleMeasure S.L Ly)-
            (∫ z, p₀ z*Real.log (p₀ z) ∂rectangleMeasure S.L Ly) =
              -(∫ w, F w ∂activeRectMeasure t S.L Ly)) ∧
          ((∫ z, U t z*Real.log (U t z/q (t,z.1)) ∂rectangleMeasure S.L Ly)-
            (∫ z, p₀ z*Real.log (p₀ z/q (0,z.1)) ∂rectangleMeasure S.L Ly) =
              -(∫ w, F w ∂activeRectMeasure t S.L Ly)-
                ∫ r in 0..t, ∫ x in Icc 0 S.L,
                  ((partialY (partialY S.a) (r,x)+partialY S.a (r,x))*q (r,x)-
                    S.a (r,x)*S.classicalDensity.jet 1 (r,x)^2/q (r,x))/2) := by
  intro M q
  let Q := S.classicalDensity
  have iP := hp.integrable (by norm_num)
  have iP₀ := i₀.integrable (by norm_num)
  obtain ⟨eq,⟨B,hq⟩,hM,hMB,m,hm,hDM⟩ := Q.energy_marginal_and_moment
    p d hy perX hd ha ha₀ hv₀ haB hV hp hX hwx np p₀ iP₀ hq₀ hw
  have haE : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly, (w.1,w.2.1)∈Icc 0 S.T ×ˢ Icc 0 S.L := by
    have hh : ∀ᵐ r ∂activeTimeMeasure S.T, r ∈ Icc 0 S.T :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
    have ht : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly, w.1 ∈ Icc 0 S.T :=
      Measure.quasiMeasurePreserving_fst.ae hh
    have hz : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly, w.2 ∈ Icc 0 S.L ×ˢ Icc 0 Ly :=
      Measure.quasiMeasurePreserving_snd.ae (rectangleMeasure_ae_mem S.L Ly)
    exact (ht.and hz).mono (fun _ h => ⟨h.1,h.2.1⟩)
  have hEll : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly,
      a₀ ≤ (d w.1).a w.2.1 ∧ v₀ ≤ (d w.1).V w.2 ∧ η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar :=
    (haE.and (hV.and hC)).mono (fun w h => ⟨(haB (w.1,w.2.1) h.1).1,h.2.1.1,h.2.2.1,h.2.2.2⟩)
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure S.T) (volume.restrict (Icc 0 S.L)) ν
  have iMp : MemLp (fun w => m (w.1,w.2.1)*p.density w) 2 (activeRectMeasure S.T S.L Ly) := by
    rcases hπ with hπ | ⟨m₀,hm₀,hDm₀,hMp⟩
    · have h := memLp_conditional_density_price_product m (p.scalarMarginal Ly)
        (fun w => p.density (w.1.1,(w.1.2,w.2))) B P hm (hp.comp_measurePreserving e) hq hπ
      exact h.comp_measurePreserving e.symm
    · have eq : m₀ =ᵐ[activePriceMeasure S.T S.L] m := by
        apply ae_eq_prod_of_ae_fibres (activeTimeMeasure S.T) (volume.restrict (Icc 0 S.L)) hm₀ hm.aemeasurable
        filter_upwards [hDm₀,hDM] with t hm₀ hm
        exact hm₀.derivative_unique hm.2 S.hL
      exact hMp.ae_eq ((e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae eq)).mono
        (fun w hw => congrArg (·*p.density w) hw))
  obtain ⟨iJx,iJy,hdiv,U,hU,htr,hr,iF,iQ,iDx,iDy,hE⟩ :=
    p.energy_entropy_balance d M m S.hT S.hL hy perX perY hd ha₀ hv₀ hv₁ hη₀ hρstar
      hEll hM hMB (hDM.mono (fun _ h => h.1)) hm hq iMp hp hX hY hwx hwy np p₀ i₀ n₀ hw law hl hμ h₀
  have heMass : ∀ᵐ t ∂activeTimeMeasure S.T, (∫ z, p.density (t,z) ∂rectangleMeasure S.L Ly)=
      ∫ z, p₀ z ∂rectangleMeasure S.L Ly := by
    rw [torus_density_integral_eq_one p₀ i₀.aemeasurable n₀ (law 0) h₀]
    filter_upwards [hμ,hp.aestronglyMeasurable.prodMk_left,Measure.ae_ae_of_ae_prod np] with t ht ht' hn
    exact torus_density_integral_eq_one _ ht'.aemeasurable hn (law t) ht
  have hc := Q.conditional_entropy_subtraction hy U p.density p₀
    (fun t => -(∫ w, energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative w/p.density w+
      energyPriceDrift d M m w*p.priceDerivative w+energyFactorDrift d w*p.factorDerivative w
      ∂activeRectMeasure t S.L Ly)) hU i₀ n₀ htr iP np hr eq heMass hE
  exact ⟨eq,m,hm,hDM.mono (fun _ h => h.2),iJx,iJy,hdiv,
    TestsRealDivergenceFrom.has_time_derivative_memLp_hminusOne S.hL hy iJx iJy hdiv,U,hU,htr,hr,iF,(iQ.add iDx).add iDy,iQ,iDx,iDy,
    fun t ht => ⟨hE t ht,hc t ht⟩⟩

private theorem deriv_price_slice {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun y => f (t,y)) x = partialY f (t,x) := by
  exact ((hf (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv

set_option maxHeartbeats 650000 in
/-- The energy entropy identity on the closed periodic cylinder.
The scalar input of Lemma 13.4 is constructed from the stated
coefficient and initial law. The current may be controlled by (15.38)
or by the alternative product assumption of Remark 15.15. -/
theorem CalibratedDensityFields.lemma1514_from_book
    {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T)
    {a₀ a₁ v₀ v₁ η₀ ρstar P : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (hv₁ : 0 < v₁) (hη₀ : 0 < η₀) (hρstar : ρstar < 1)
    (haB : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hV : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hC : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly,
      η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar)
    (hπ : (∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, (p.density (tx.1,(tx.2,y))/p.scalarMarginal Ly tx)^2)≤P^2) ∨
      p.HasEnergyMomentProduct d T Lx Ly)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hX : MemLp p.priceDerivative 2 (activeRectMeasure T Lx Ly))
    (hY : MemLp p.factorDerivative 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (n₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (q₀ : ℝ → ℝ) (cq₀ : ContDiff ℝ ∞ q₀) (pq₀ : ∀ x, 0 < q₀ x)
    (per₀ : Function.Periodic q₀ Lx) (hq₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] q₀)
    (hw : let M := p.conditionalVariance Ly d
      TestsPeriodicForward T Lx Ly p.density p₀
        (periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d)))
    (law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl : ContinuousOn law (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p.density (t,z)))).map (normalizedTorusPoint Lx Ly))
    (h₀ : (law 0 : Measure _) =
      ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly)) :
    let M := p.conditionalVariance Ly d
    ∃ q qx : ℝ × ℝ → ℝ, Continuous q ∧ Continuous qx ∧
      (∀ t, Function.Periodic (fun x => q (t,x)) Lx) ∧
      (∀ t ∈ Icc 0 T, ∀ x, 0 < q (t,x)) ∧ (∀ x, q (0,x)=q₀ x) ∧
      (∀ t x, HasDerivAt (fun y => q (t,y)) (qx (t,x)) x) ∧
      p.scalarMarginal Ly =ᵐ[activePriceMeasure T Lx] q ∧
    ∃ m : ℝ × ℝ → ℝ, MemLp m 2 (activePriceMeasure T Lx) ∧
      (∀ᵐ t ∂activeTimeMeasure T,
        HasPeriodicIntervalWeakDerivative Lx (fun x => Real.log (M (t,x))) (fun x => m (t,x))) ∧
      let Jx := fun w => p.priceFluxDerivative d M m w+p.priceFlux d M w+2*p.mixedFluxDerivative d M w
      let Jy := fun w => p.factorFluxDerivative d w-2*p.driftFlux d w
      MemLp Jx 2 (activeRectMeasure T Lx Ly) ∧ MemLp Jy 2 (activeRectMeasure T Lx Ly) ∧
      TestsRealDivergenceFrom T Lx Ly p.density Jx Jy p₀ ∧
      HasPeriodicTimeDerivativeHminusOne T Lx Ly p.density p₀ ∧
      ∃ U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)),
        ContinuousOn U (Icc 0 T) ∧ (∀ᵐ z ∂rectangleMeasure Lx Ly, U 0 z=p₀ z) ∧
        (∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p.density (t,z)) ∧
        Integrable (fun w => (p.priceDerivative w^2+p.factorDerivative w^2)/p.density w)
          (activeRectMeasure T Lx Ly) ∧
        let F := fun w => energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative w/p.density w+
          energyPriceDrift d M m w*p.priceDerivative w+energyFactorDrift d w*p.factorDerivative w
        Integrable F (activeRectMeasure T Lx Ly) ∧
        Integrable (fun w => energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative w/p.density w)
          (activeRectMeasure T Lx Ly) ∧
        Integrable (fun w => energyPriceDrift d M m w*p.priceDerivative w) (activeRectMeasure T Lx Ly) ∧
        Integrable (fun w => energyFactorDrift d w*p.factorDerivative w) (activeRectMeasure T Lx Ly) ∧
        ∀ t ∈ Icc 0 T,
          ((∫ z, U t z*Real.log (U t z) ∂rectangleMeasure Lx Ly)-
            (∫ z, p₀ z*Real.log (p₀ z) ∂rectangleMeasure Lx Ly) =
              -(∫ w, F w ∂activeRectMeasure t Lx Ly)) ∧
          ((∫ z, U t z*Real.log (U t z/q (t,z.1)) ∂rectangleMeasure Lx Ly)-
            (∫ z, p₀ z*Real.log (p₀ z/q (0,z.1)) ∂rectangleMeasure Lx Ly) =
              -(∫ w, F w ∂activeRectMeasure t Lx Ly)-
                ∫ r in 0..t, ∫ x in Icc 0 Lx,
                  ((deriv (deriv (d r).a) x + deriv (d r).a x)*q (r,x)-
                    (d r).a x*qx (r,x)^2/q (r,x))/2) := by
  intro M
  have mass₀ : (∫ x in Icc 0 Lx, q₀ x)=1 := by
    have e := torus_density_integral_eq_one p₀ i₀.aemeasurable n₀ (law 0) h₀
    rw [rectangleMeasure, integral_prod _ (i₀.integrable (by norm_num))] at e
    exact (integral_congr_ae hq₀.symm).trans e
  obtain ⟨a,ca,pa,na,ea⟩ := exists_positive_smooth_periodic_cylinder_extension hT hx hd.price
    (fun t ht x => by rw [← perX t ht]; exact (d t).per_a x)
    (fun w _ => (d w.1).pa w.2)
  let S : SmoothPeriodicScalarInput := ⟨T,hT,Lx,hx,a,ca,na,pa,q₀,cq₀,pq₀,per₀,mass₀⟩
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : S.a (t,x)=(d t).a x :=
    ea (show (t,x) ∈ Icc 0 T ×ˢ univ from ⟨ht,mem_univ _⟩)
  let Q := S.classicalDensity
  obtain ⟨eq,m,hm,hDm,iJx,iJy,hdiv,hTime,U,cU,U₀,hU,iF,iSum,iQ,iDx,iDy,hE⟩ :=
    p.lemma1514_of_scalarInput S d hy perX perY hd ha ha₀ hv₀ hv₁ hη₀ hρstar haB hV hC hπ
      hp hX hY hwx hwy np p₀ i₀ n₀ hq₀ hw law hl hμ h₀
  refine ⟨Q.jet 0,Q.jet 1,Q.continuous 0,Q.continuous 1,Q.periodic 0,Q.positive,Q.initial,
    Q.spatial 0,eq,m,hm,hDm,iJx,iJy,hdiv,hTime,U,cU,U₀,hU,iF,iSum,iQ,iDx,iDy,?_⟩
  intro t ht
  have e := hE t ht
  refine ⟨e.1,e.2.trans ?_⟩
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc 0 T := by
    rw [uIcc_of_le ht.1] at hr
    exact ⟨hr.1,hr.2.trans ht.2⟩
  have he : (fun x => S.a (r,x))=(d r).a := funext (ha r hr')
  have h₁ : (fun x => partialY S.a (r,x)) = deriv (d r).a := by
    rw [← he]
    exact funext fun x => (deriv_price_slice (ca.differentiable (by simp)) r x).symm
  have h₂ (x : ℝ) : partialY (partialY S.a) (r,x) = deriv (deriv (d r).a) x := by
    rw [← deriv_price_slice ((smooth_partialY a ca).differentiable (by simp)) r x,h₁]
  apply integral_congr_ae
  filter_upwards [] with x
  change ((partialY (partialY S.a) (r,x)+partialY S.a (r,x))*Q.jet 0 (r,x)-
      S.a (r,x)*Q.jet 1 (r,x)^2/Q.jet 0 (r,x))/2 =
    ((deriv (deriv (d r).a) x + deriv (d r).a x)*Q.jet 0 (r,x)-
      (d r).a x*Q.jet 1 (r,x)^2/Q.jet 0 (r,x))/2
  rw [h₂,show partialY S.a (r,x)=deriv (d r).a x from congrFun h₁ x,ha r hr']

end LSV
