/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicScalarMarginalIdentification
import LSV.StrongExistence.WeakRelativeInitialBalance

/-! Identification of the periodic comparator marginal in the relative entropy proof. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The weak density's actual marginal is the classical comparator's
marginal, by scalar distributional uniqueness at the original initial
price density. The result also identifies its weak price derivative. -/
theorem weak_price_eq_classical (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (h₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] fun x => p₂.price (0,x))
    (hw : let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
      TestsPeriodicForward T Lx Ly p₁.density p₀
        (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) q))) :
    ((fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2)
      =ᵐ[activePriceMeasure T Lx] p₂.price) ∧
    ((fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, p₁.priceDerivative (tx.1,(tx.2,y)))
      =ᵐ[activePriceMeasure T Lx] fun tx => deriv (fun x => p₂.price (tx.1,x)) tx.2) := by
  let Q := p₂.toScalarPriceCurve hT hx hy perX perY
  let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
  let M := p₁.varianceMoment (fun w => (d w.1).V w.2) q
  have eq := Q.eq_calibrated_weak_marginal hT hx perX hd ha₀ hv₀ ha hv p₁.density
    (p₁.mixedFlux d M) (p₁.factorFlux d) (p₁.driftFlux d)
    p₁.density_L2 p₁.nonnegative p₀ i₀ h₀ hw
  obtain ⟨hQx,_,hwQ,_⟩ := p₂.periodic_price_weak_derivatives hT hx hy perX hd hj
  exact ⟨eq,periodic_price_derivative_marginal hx hy _ _ _ _
    (p₁.density_gradients hx hy).1 eq hQx hwQ⟩

end ClassicalCalibratedPeriodicSolution
end LSV
