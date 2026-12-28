/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightHeavyRankForcing
import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction

/-! The rank-one source is the same horizontal flux under both weights. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

/-- The heavy rank-one forcing uses the original gamma moments computed
from the light state. Its representative is the physical normalized flux. -/
theorem cirLightToHeavyRankForcing_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j true))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j true))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j true))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖c z‖ ≤ C)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    cirLightToHeavyRankForcing hν hr j ha hb hc hA hB hC u
      =ᵐ[cirEnergyMeasure ν rate j true] fun z =>
        a z*kx z.1*Real.sqrt (rate*z.2/ν)+
          b z*k z.1*(Real.sqrt (rate*z.2/ν))⁻¹+c z*k z.1*Real.sqrt (rate*z.2/ν) := by
  intro k kx
  exact cirRankOneFluxFromMoments_ae hν hr j true ha hb hc hA hB hC k kx

/-- Treating the light state's rank-one term as a heavy source preserves
its representative in the light measure. -/
theorem cirLightToHeavyRankForcing_agrees_on_light {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j true))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j true))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j true))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖c z‖ ≤ C)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let μ₀ := cirEnergyMeasure ν rate j false
    let μ₁ := cirEnergyMeasure ν rate j true
    let hs : μ₀ ≪ μ₁ := Measure.absolutelyContinuous_of_le (by
      dsimp only [μ₀,μ₁]
      rw [cirLightEnergyMeasure_eq_prod]
      exact cirLightMeasure_le hν hr j true)
    cirLightToHeavyRankForcing hν hr j ha hb hc hA hB hC u =ᵐ[μ₀]
      cirRankOneHorizontalFlux hν hr j false (ha.mono_ac hs) (hb.mono_ac hs) (hc.mono_ac hs)
        (hs.ae_le hA) (hs.ae_le hB) (hs.ae_le hC) u := by
  intro μ₀ μ₁ hs
  exact (hs.ae_eq (cirLightToHeavyRankForcing_ae hν hr j ha hb hc hA hB hC u)).trans
    (cirRankOneHorizontalFlux_ae hν hr j false (ha.mono_ac hs) (hb.mono_ac hs) (hc.mono_ac hs)
      (hs.ae_le hA) (hs.ae_le hB) (hs.ae_le hC) u).symm

end DufetelleMath.MathematicalFinance
