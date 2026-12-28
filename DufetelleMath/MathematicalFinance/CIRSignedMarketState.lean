/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMarketBranch
import DufetelleMath.MathematicalFinance.CIRObservedMarketProperty
import DufetelleMath.MathematicalFinance.CIRSignedFluxCoordinates
import DufetelleMath.MathematicalFinance.CIRCurrentRankIdentity

/-! Signed calibration and flux observations on the physical market branch. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)

local notation "P[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "V[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "U[" n "]" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "D₀[" n "," hs "]" => @cirScalarPriceTimeAlgebraData T hT.le (n+1) hs
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

/-- Actual observations for the solution to a market perturbation. -/
def IsCIRSignedMarketState (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B)
    (P : Eqn) (stationary : Bool) (tol : ℝ) (w : Mark[n]) (x : X[n]) : Prop :=
  @IsObservedSignedState X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    (G[n]).1 (G[n]).2 (D[n]).1 D₀[n,hs] (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n m₀) (cirPairedMomentTrace hν hr hT n m₁)
    (fun z p => P[n] z p b g c e) (fun z p x => V[n] z p x b g c e)
    (U[n] P) stationary tol (@cirWeakMarketValue T (n+1) w) x

/-- A property of all fixed points, with the original analytic branch
and uniqueness in the entire physical ball. -/
def HasCIRPhysicalMarketBranchWith (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    (Good : Mark[n] → X[n] → Prop) : Prop :=
  @HasObservedMarketBranchWith X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b g c e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b g c e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r d
    (CIRWeakMarket T (n+1)) _ _ (@cirWeakMarketValue T (n+1)) (cirMarketAlgebraBudget T (n+1)) ε Good

end DufetelleMath.MathematicalFinance
