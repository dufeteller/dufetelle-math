/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeEntropyUniqueness
import LSV.StrongExistence.WeakRelativeMarginalIdentification

/-! Proposition 15.13 with the actual weak marginal and its weak
derivative. Scalar regularity is a consequence of calibration. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- Definition 15.11 with the actual marginal, its weak derivative
obtained by integrating the weak price derivative, and the original
initial marginal. -/
def PeriodicFisherDensity.HasOwnConditionalEntropyBound {T Lx Ly : ℝ}
    (p : PeriodicFisherDensity T Lx Ly) (d : ℝ → PeriodicLSVCoefficients) (p₀ : ℝ × ℝ → ℝ) : Prop :=
  p.HasConditionalEntropyBoundAt d
    (fun tx => marginal Ly (fun z => p.density (tx.1,z)) tx.2)
    (fun tx => ∫ y in Icc 0 Ly, p.priceDerivative (tx.1,(tx.2,y)))
    (marginal Ly p₀) p₀

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- All inputs expressed with the common smooth scalar representative
are derived from calibration and admissibility of the weak solution. -/
theorem weak_relative_entropy_common_price (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (h₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] fun x => p₂.price (0,x))
    (hAd : p₁.HasOwnConditionalEntropyBound d p₀)
    (hw : let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
      TestsPeriodicForward T Lx Ly p₁.density p₀
        (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) q))) :
    (∀ᵐ tx ∂activePriceMeasure T Lx, marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx) ∧
    p₁.HasConditionalEntropyBound d p₂.price p₀ ∧
    TestsPeriodicForward T Lx Ly p₁.density p₀
      (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) p₂.price)) := by
  obtain ⟨eq,eqx⟩ := p₂.weak_price_eq_classical p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ ha hv p₀ i₀ h₀ hw
  refine ⟨eq,PeriodicFisherDensity.HasConditionalEntropyBoundAt.congr_marginal eq eqx h₀ hAd,?_⟩
  apply TestsPeriodicForward.congr_calibrated_moment p₁ d p₀ hw
  filter_upwards [eq] with tx ht
  change marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx at ht
  unfold PeriodicFisherDensity.varianceMoment
  dsimp only
  rw [ht]

/-- The full estimate (15.37) under equality of the initial price
marginals, for an arbitrary entropy-admissible weak solution. -/
theorem proposition1513 (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (h₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] fun x => p₂.price (0,x))
    (hAd : p₁.HasOwnConditionalEntropyBound d p₀)
    (hw : let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
      TestsPeriodicForward T Lx Ly p₁.density p₀
        (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) q))) :
    let R := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂rectangleMeasure Lx Ly
    let R₀ := ∫ z, p₀ z*Real.log (p₀ z/p₂.density (0,z)) ∂rectangleMeasure Lx Ly
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂activeTimeMeasure T,
      R t ≤ R₀*Real.exp (C*(∫ s in 0..t, (p₂.relativeComparisonBound s)^2)) := by
  obtain ⟨hq,hAd',hw'⟩ := p₂.weak_relative_entropy_common_price p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ ha hv p₀ i₀ h₀ hAd hw
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx ∈ Icc 0 T ×ˢ Icc 0 Lx :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  exact p₂.proposition1513_relative_entropy_same_marginal p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ hρstar (ht.mono ha) hv hρ hq p₀ i₀ hAd' hw'

/-- The uniqueness conclusion of Proposition 15.13 for an arbitrary
admissible weak law with the same initial joint density. -/
theorem _root_.DufetelleMath.MathematicalFinance.periodic_calibrated_weak_strong_uniqueness (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hAd : p₁.HasOwnConditionalEntropyBound d p₀)
    (hw : let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
      TestsPeriodicForward T Lx Ly p₁.density p₀
        (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) q)))
    (hinit : p₀ =ᵐ[rectangleMeasure Lx Ly] fun z => p₂.density (0,z))
    (μ₁ μ₂ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (h₁ : ContinuousOn μ₁ (Icc 0 T)) (h₂ : ContinuousOn μ₂ (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (μ₁ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁.density (t,z)))).map (normalizedTorusPoint Lx Ly) ∧
      (μ₂ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂.density (t,z)))).map (normalizedTorusPoint Lx Ly)) :
    p₁.density =ᵐ[activeRectMeasure T Lx Ly] p₂.density ∧ EqOn μ₁ μ₂ (Icc 0 T) := by
  have h₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] fun x => p₂.price (0,x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hinit] with x hx
    exact integral_congr_ae hx
  obtain ⟨hq,hAd',hw'⟩ := p₂.weak_relative_entropy_common_price p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ ha hv p₀ i₀ h₀ hAd hw
  let Q := p₂.toScalarPriceCurve hT hx hy perX perY
  exact p₂.proposition1513_one_time_laws p₁ hT hx hy perX perY hd hj ha₀ hv₀ hρstar
    ha hv hρ Q Filter.EventuallyEq.rfl hq p₀ i₀ hAd' hw' hinit μ₁ μ₂ h₁ h₂ hμ

end ClassicalCalibratedPeriodicSolution
end LSV
