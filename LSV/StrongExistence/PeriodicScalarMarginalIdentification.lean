/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalScalarFluxTests
import LSV.StrongExistence.PeriodicScalarDistributionUniqueness
import LSV.StrongExistence.PeriodicEntropyScalarProjection

/-! Identification of the marginal of an arbitrary calibrated weak
density under the coefficient and initial-trace assumptions of §15.7. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- A continuous quantity on the closed time-price cell is bounded
and measurable for the active time-price measure. -/
theorem memLp_top_of_continuousOn_price_cell {T L : ℝ} {a : ℝ × ℝ → ℝ}
    (h : ContinuousOn a (Icc 0 T ×ˢ Icc 0 L)) :
    MemLp a ∞ (activePriceMeasure T L) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T L, tx ∈ Icc 0 T ×ˢ Icc 0 L :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hm : AEStronglyMeasurable a (activePriceMeasure T L) := by
    unfold activePriceMeasure activeTimeMeasure
    rw [Measure.prod_restrict]
    exact (h.mono (fun _ hw => ⟨Ioc_subset_Icc_self hw.1,hw.2⟩)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Icc)
  exact memLp_top_of_bound hm B (ht.mono hB)

/-- The calibrated price flux of a density with its own conditional
moment, including where the marginal is zero. -/
def periodicCalibratedPriceFlux (Ly : ℝ) (d : ℝ → PeriodicLSVCoefficients)
    (p : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let q := marginal Ly (fun z => p (w.1,z)) w.2.1
  let N := ∫ y in Icc 0 Ly, (d w.1).V (w.2.1,y)*p (w.1,(w.2.1,y))
  ((d w.1).a w.2.1*(d w.1).V w.2)*p w/(N/q)

/-- The price projection of any nonnegative (L^2) calibrated weak
density is the classical solution with the same initial marginal.
This applies before any Fisher estimate for the density. -/
theorem ClassicalScalarPriceCurve.eq_calibrated_weak_marginal
    {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
    (Q : ClassicalScalarPriceCurve d T Lx) (hT : 0 < T) (hx : 0 < Lx)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (hd : SmoothPeriodicCoefficientFamily d T)
    {a₀ a₁ v₀ v₁ : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (p C H J : ℝ × (ℝ × ℝ) → ℝ) (iP₂ : MemLp p 2 (activeRectMeasure T Lx Ly))
    (hn : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (h₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] fun x => Q.density (0,x))
    (hw : TestsPeriodicForward T Lx Ly p p₀
      (periodicGeneratorJetFluxes (periodicCalibratedPriceFlux Ly d p) C H J)) :
    (fun tx : ℝ × ℝ => marginal Ly (fun z => p (tx.1,z)) tx.2) =ᵐ[activePriceMeasure T Lx] Q.density := by
  let a := fun tx : ℝ × ℝ => (d tx.1).a tx.2
  let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p (tx.1,z)) tx.2
  let v := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let N := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*p (tx.1,(tx.2,y))
  let M := fun tx => N tx/q tx
  let P := periodicCalibratedPriceFlux Ly d p
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have cA : ContinuousOn a (Icc 0 T ×ˢ Icc 0 Lx) :=
    hd.price.continuousOn.mono (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have cV : ContinuousOn v (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    hd.variance.continuousOn.mono (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have mA := memLp_top_of_continuousOn_price_cell cA
  have mV := memLp_top_of_continuousOn_cylinder cV
  have hvp : MemLp (fun w => v w*p w) 2 (activeRectMeasure T Lx Ly) :=
    mV.mul iP₂
  let reassoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hPF := calibrated_price_flux_memLp_two (activePriceMeasure T Lx)
    (volume.restrict (Icc 0 Ly)) (p ∘ reassoc) (v ∘ reassoc)
    (iP₂.comp_measurePreserving e)
    (mV.comp_measurePreserving e).aestronglyMeasurable (e.quasiMeasurePreserving.ae hn)
    hv₀ (e.quasiMeasurePreserving.ae hv)
  have iP : Integrable P (activeRectMeasure T Lx Ly) := by
    have haM : MemLp (fun w : ℝ × (ℝ × ℝ) => a (w.1,w.2.1)) ∞ (activeRectMeasure T Lx Ly) :=
      (mA.comp_fst (volume.restrict (Icc 0 Ly))).comp_measurePreserving e.symm
    have hQ : MemLp (fun w : ℝ × (ℝ × ℝ) => v w*p w/M (w.1,w.2.1)) 2
        (activeRectMeasure T Lx Ly) := hPF.comp_measurePreserving e.symm
    have hm : MemLp (fun w : ℝ × (ℝ × ℝ) => a (w.1,w.2.1)*
        (v w*p w/M (w.1,w.2.1))) 2 (activeRectMeasure T Lx Ly) := haM.mul hQ
    apply (hm.integrable (by norm_num)).congr
    exact ae_of_all _ (fun w => by
      change a (w.1,w.2.1)*(v w*p w/M (w.1,w.2.1))=P w
      dsimp [a,v,P,M,N,periodicCalibratedPriceFlux]
      ring)
  have hmass := calibrated_price_flux_fibre_mass (activePriceMeasure T Lx)
    (volume.restrict (Icc 0 Ly)) (p ∘ reassoc) (v ∘ reassoc)
    (e.integrable_comp_of_integrable (iP₂.integrable (by norm_num)))
    (e.integrable_comp_of_integrable (hvp.integrable (by norm_num)))
    (e.quasiMeasurePreserving.ae hn) hv₀ (e.quasiMeasurePreserving.ae (hv.mono (fun _ hw => hw.1)))
  have hcal : ∀ᵐ tx ∂activePriceMeasure T Lx, (∫ y in Icc 0 Ly, P (tx.1,(tx.2,y)))=a tx*q tx := by
    filter_upwards [hmass] with tx ht
    have hh (y : ℝ) : P (tx.1,(tx.2,y))=a tx*(v (tx.1,(tx.2,y))*p (tx.1,(tx.2,y))/M tx) := by
      dsimp [P,periodicCalibratedPriceFlux,M,N,q,a,v]
      ring
    simp_rw [hh,integral_const_mul]
    exact congrArg (a tx*·) ht
  obtain ⟨mq,hq⟩ := hw.price_tests_with_initial p P C H J p₀ a iP₂ iP i₀ hcal mA
  have mQ : MemLp Q.density 2 (activePriceMeasure T Lx) :=
    (memLp_top_of_continuousOn_price_cell Q.continuous_density).mono_exponent (by simp)
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx ∈ Icc 0 T ×ˢ Icc 0 Lx :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  exact hq.eq_of_initial_eq hT hx ha₀ a q Q.density _ _ mq mQ mA.aestronglyMeasurable
    (ht.mono ha) h₀ (Q.tests_with_initial hT hx perX)

end LSV
