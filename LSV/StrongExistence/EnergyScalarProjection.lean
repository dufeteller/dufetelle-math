/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyConditionalMoment
import LSV.StrongExistence.PeriodicScalarMarginalIdentification
import LSV.ScalarConstructedClassicalDensity

/-! The scalar solution of Lemma 13.4 supplies the price representative
for the energy calculation. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- View the scalar density constructed in Lemma 13.4 as a classical
price curve for the corresponding time-price coefficient. -/
def ClassicalPeriodicScalarDensity.toPriceCurve {S : SmoothPeriodicScalarInput}
    (Q : ClassicalPeriodicScalarDensity S) (d : ℝ → PeriodicLSVCoefficients)
    (ha : ∀ t ∈ Icc 0 S.T, ∀ x, S.a (t,x)=(d t).a x) :
    ClassicalScalarPriceCurve d S.T S.L where
  density := Q.jet 0
  temporalDerivative := fun w => (scalarProductJet S.a Q.jet 2 w+scalarProductJet S.a Q.jet 1 w)/2
  continuous_density := (Q.continuous 0).continuousOn
  continuous_temporalDerivative := (((scalarProductJet_continuous S.a S.smooth_a _ Q.continuous 2).add
    (scalarProductJet_continuous S.a S.smooth_a _ Q.continuous 1)).div_const 2).continuousOn
  time_derivative := by
    intro t ht x _
    exact (Q.time_equation 0 t (Ioo_subset_Icc_self ht) x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  spatial_regular := fun t _ => (Q.smooth_space 0 t).of_le (by simp)
  periodic := fun t _ => Q.periodic 0 t
  forward := by
    intro t ht x _
    have hP : (fun y => (d t).a y*Q.jet 0 (t,y)) = fun y => scalarProductJet S.a Q.jet 0 (t,y) :=
      funext (fun y => by rw [← ha t (Ioo_subset_Icc_self ht)]; rfl)
    have h₁ : deriv (fun y => (d t).a y*Q.jet 0 (t,y))=fun y => scalarProductJet S.a Q.jet 1 (t,y) :=
      funext (fun y => by
        rw [hP]
        exact (scalarProductJet_hasDerivAt S.a S.smooth_a Q.jet Q.spatial 0 t y).deriv)
    have h := scalarProductJet_hasDerivAt S.a S.smooth_a Q.jet Q.spatial 1 t x
    unfold scalarForward
    rw [h₁]
    simp only [show ∀ y, (d t).a y*Q.jet 0 (t,y)=scalarProductJet S.a Q.jet 0 (t,y)
      from congrFun hP]
    exact ((h.add (scalarProductJet_hasDerivAt S.a S.smooth_a Q.jet Q.spatial 0 t x)).div_const 2).deriv.symm

/-- The selected scalar density has uniformly positive lower and finite
upper bounds and a bounded logarithmic price derivative on the
closed cylinder. -/
theorem ClassicalPeriodicScalarDensity.price_log_bounds {S : SmoothPeriodicScalarInput}
    (Q : ClassicalPeriodicScalarDensity S) :
    ∃ q₀ q₁ B : ℝ, 0<q₀ ∧ ∀ tx ∈ Icc 0 S.T ×ˢ Icc 0 S.L,
      Q.jet 0 tx ∈ Icc q₀ q₁ ∧ |Q.jet 1 tx/Q.jet 0 tx|≤B := by
  let R := Icc (0:ℝ) S.T ×ˢ Icc 0 S.L
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have h₀ : (0,0) ∈ R := ⟨⟨le_rfl,S.hT.le⟩,⟨le_rfl,S.hL.le⟩⟩
  obtain ⟨w,hw,hmin⟩ := hR.exists_isMinOn ⟨_,h₀⟩ (Q.continuous 0).continuousOn
  obtain ⟨q₁,hmax⟩ := hR.exists_bound_of_continuousOn (Q.continuous 0).continuousOn
  have hlog : ContinuousOn (fun tx => Q.jet 1 tx/Q.jet 0 tx) R :=
    (Q.continuous 1).continuousOn.div (Q.continuous 0).continuousOn
      (fun tx ht => (Q.positive _ ht.1 _).ne')
  obtain ⟨B,hB⟩ := hR.exists_bound_of_continuousOn hlog
  refine ⟨Q.jet 0 w,q₁,B,Q.positive _ hw.1 _,fun tx ht => ⟨⟨hmin ht,?_⟩,?_⟩⟩
  · exact (Real.le_norm_self _).trans (hmax tx ht)
  · simpa only [Real.norm_eq_abs] using hB tx ht

/-- The selected scalar density determines the weak solution's price
marginal, the weak logarithmic derivative of its own moment, and the
bounds on the marginal needed in the energy estimate. -/
theorem ClassicalPeriodicScalarDensity.energy_marginal_and_moment
    {S : SmoothPeriodicScalarInput} (Q : ClassicalPeriodicScalarDensity S)
    {Ly : ℝ} (p : CalibratedDensityFields) (d : ℝ → PeriodicLSVCoefficients) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 S.T, (d t).Lx=S.L) (hd : SmoothPeriodicCoefficientFamily d S.T)
    (ha : ∀ t ∈ Icc 0 S.T, ∀ x, S.a (t,x)=(d t).a x)
    {a₀ a₁ v₀ v₁ : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (haB : ∀ tx ∈ Icc 0 S.T ×ˢ Icc 0 S.L, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hV : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure S.T S.L Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hp : MemLp p.density 2 (activeRectMeasure S.T S.L Ly))
    (hpx : MemLp p.priceDerivative 2 (activeRectMeasure S.T S.L Ly))
    (hx : HasPeriodicSpaceTimeWeakDerivative S.T S.L Ly p.density p.priceDerivative (1,0))
    (hn : 0 ≤ᵐ[activeRectMeasure S.T S.L Ly] p.density)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure S.L Ly))
    (h₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 S.L)] S.r)
    (hw : let M := p.conditionalVariance Ly d
      TestsPeriodicForward S.T S.L Ly p.density p₀
        (periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d))) :
    let M := p.conditionalVariance Ly d
    p.scalarMarginal Ly =ᵐ[activePriceMeasure S.T S.L] Q.jet 0 ∧
    (∃ B, ∀ᵐ tx ∂activePriceMeasure S.T S.L, 0<p.scalarMarginal Ly tx ∧ p.scalarMarginal Ly tx≤B) ∧
    AEStronglyMeasurable M (activePriceMeasure S.T S.L) ∧
    (∀ᵐ tx ∂activePriceMeasure S.T S.L, M tx ∈ Icc v₀ v₁) ∧
    ∃ m : ℝ × ℝ → ℝ, MemLp m 2 (activePriceMeasure S.T S.L) ∧
      ∀ᵐ t ∂activeTimeMeasure S.T,
        HasPeriodicIntervalWeakDerivative S.L (fun x => M (t,x)) (fun x => M (t,x)*m (t,x)) ∧
        HasPeriodicIntervalWeakDerivative S.L (fun x => Real.log (M (t,x))) (fun x => m (t,x)) := by
  intro M
  have he₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 S.L)] fun x => (Q.toPriceCurve d ha).density (0,x) :=
    h₀.mono (fun x h => h.trans (Q.initial x).symm)
  have he : p.scalarMarginal Ly =ᵐ[activePriceMeasure S.T S.L] Q.jet 0 :=
    (Q.toPriceCurve d ha).eq_calibrated_weak_marginal S.hT S.hL perX hd ha₀ hv₀ haB hV
      p.density (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d) hp hn p₀ i₀ he₀ hw
  obtain ⟨q₀,q₁,B,hq₀,hqB⟩ := Q.price_log_bounds
  have ht : ∀ᵐ t ∂activeTimeMeasure S.T, t∈Icc 0 S.T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
  have hc : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure S.T S.L, tx ∈ Icc 0 S.T ×ˢ Icc 0 S.L :=
    (Measure.quasiMeasurePreserving_fst.ae ht).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hQ : ∀ᵐ t ∂activeTimeMeasure S.T, HasPeriodicIntervalWeakDerivative S.L
      (fun x => Q.jet 0 (t,x)) (fun x => Q.jet 1 (t,x)) := ae_of_all _ (fun t =>
    periodic_interval_weak_of_smooth S.L S.hL _ _ (Q.smooth_space 0 t)
      (Q.spatial 0 t) (by simpa only [zero_add] using Q.periodic 0 t 0))
  refine ⟨he,⟨q₁,?_⟩,p.conditionalVariance_log_derivative d (Q.jet 0) (Q.jet 1) S.hT S.hL hy
    hd perX hv₀ hq₀ hV hp hpx hx hn (Q.continuous 0).aestronglyMeasurable
    (Q.continuous 1).aestronglyMeasurable hQ (hc.mono (fun w h => ⟨(hqB w h).1.1,(hqB w h).2⟩)) he⟩
  filter_upwards [hc,he] with tx ht' hr
  rw [hr]
  exact ⟨hq₀.trans_le (hqB tx ht').1.1,(hqB tx ht').1.2⟩

end LSV
