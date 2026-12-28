/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalStateSolutionMap
import DufetelleMath.MathematicalFinance.CIRFactorMomentTracePriceDerivative

/-! Order-zero light equation and pivot observation of the two-weight inverse. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "G[" j "]" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) false j
local notation "C[" j "]" => cirJetTrace (ν := ν) (rate := rate) hT false j
local notation "W[" n "," j "," u "]" => cirEnergyJetCoord hν hr hT false (n+1) 0 j u
local notation "Q" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
local notation "F[" n "," j "," y "]" => cirFluxJetCoord hν hr false (n+1) y 0 j

/-- The order-zero coordinate of the state is the time-energy embedding
of a genuine zero-trace solution driven by the light flux at that center. -/
theorem IsCIRPhysicalStateSolution.light (n : ℕ) (P : Q) {y : Y[n]} {x : X[n]}
    (h : IsCIRPhysicalStateSolution hν hr hT n P y x) (j : ℤ) :
    ∃ g : G[j], W[n,j,x.val.1] = C[j] g ∧
      (P j).light g = (P j).raw (F[n,j,y.val.1]) := by
  obtain ⟨B₀,B₁,_,_,R,he⟩ := h
  let f := @cirPhysicalHeavyInput ν rate T hν hr ι₀ ι₁ n y
  let z := cirJetFluxAt hν hr true f j
  let g := ((R j).solve z).1
  refine ⟨g,?_,(R j).light _ z (cirTwoWeightFluxPriceSpace_restrict_apply
    (T := T) hν hr n y 0 j)⟩
  have hh := he.1 0 j
  change W[n,j,x.val.1] = C[j] (iteratedDeriv 0 (cirJetOrbit hν hr false j g) 0) at hh
  rw [iteratedDeriv_zero] at hh
  exact hh.trans (congrArg C[j] (cirZeroTracePriceShift_zero_apply (T := T) hν hr (j : ℝ) false g))

end DufetelleMath.MathematicalFinance
