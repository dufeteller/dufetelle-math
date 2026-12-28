/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEstimates
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPairedPriceJets
import DufetelleMath.MathematicalFinance.CIRStationaryInitialBandEquivalences

/-! Uniform bounds on the stationary light and ranked heavy solutions. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 330000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

local notation "S[" R "," f "," i "," x "]" => ((R) i).solve ((f) i x)

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ξ : ℝ) (hT : ∀ i, 0 ≤ T i)
  (ρ : ∀ i, C(Icc (0 : ℝ) (T i),BoundedContinuousFunction ℝ ℝ))

/-- The selected stationary resolutions have a common bound in every finite order. -/
theorem cirStationaryInitialJetEquation_estimates (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i t, ContDiff ℝ (n+3 : ℕ) (ρ i t : ℝ → ℝ))
    (hρB : ∀ i k, k ≤ n+3 → ∀ t x, ‖iteratedDeriv k (ρ i t : ℝ → ℝ) x‖ ≤ M) :
    CIRPhysicalJetEstimates hν hr j T n
      (fun i => cirStationaryInitialJetEquation ha hb hν hr ξ (j i) (hT i) (ρ i)) := by
  intro B₀ B₁ hB₀ hB₁ R X data f₀ f₁ hData hMatch hFlux₀ hFlux₁
  refine exists_cirStationaryInitialPairedPriceJets hν hr ξ j T ha hb hT ρ (X := X) n hM hρ hρB data f₀ f₁
    (fun i x => (S[R,f₁,i,x]).1) (fun i x => (S[R,f₁,i,x]).2) hB₀ hB₁ hData ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hFlux₀
  · exact hFlux₁
  · exact fun i => (R i).invLight
  · exact fun i => (R i).invHeavy
  · exact fun i => (R i).boundLight
  · exact fun i => (R i).boundHeavy
  · exact fun i x => (R i).light _ _ (hMatch i x)
  · exact fun i x => (R i).heavy (f₁ i x)

end DufetelleMath.MathematicalFinance
