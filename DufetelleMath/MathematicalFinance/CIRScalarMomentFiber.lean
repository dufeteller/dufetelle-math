/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedMomentTraces

/-! Identification of a scalar trace with its physical gamma moment at each date. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

/-- Equality of the order-zero traces identifies the scalar price representative
with the gamma integral of the light pivot for almost every price. -/
theorem scalarPriceRepresentative_ae_of_cirPairedMomentTrace
    (n : ℕ) (hs : 2 ≤ n+1) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate))
    (u : cirScalarBochnerJetDomain hT.le (n+1)) (x : cirPairedEnergyJet hν hr hT.le n)
    (t : Icc (0 : ℝ) T) (j : ℤ)
    (he : cirScalarMomentRead hT n j t 0 u = cirPairedMomentTrace hν hr hT n hψ j t 0 x) :
    ∀ᵐ z : ℝ ∂volume, scalarPriceRepresentative hT.le hs u t z =
      ∫ y, ψ y * (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j x.val.1).val.1 t (z,y)
        ∂gammaMeasure ν rate := by
  have hu : scalarPriceRepresentative hT.le hs u t =ᵐ[volume] cirScalarMomentRead hT n j t 0 u :=
    scalarPriceRepresentative_ae hT.le hs u j t
  rw [he] at hu
  have hac : volume ≪ volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j) :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j z)).ne')
  exact hu.trans (hac.ae_eq (cirPivotFactorPairing_ae hν hr false j hψ
    ((cirEnergyJetCoord hν hr hT.le false (n+1) 0 j x.val.1).val.1 t)))

end DufetelleMath.MathematicalFinance
