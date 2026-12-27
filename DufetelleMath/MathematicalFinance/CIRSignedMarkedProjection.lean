/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedProjection
import DufetelleMath.MathematicalFinance.CIRProbabilityPerturbedMarkets

/-! Recover the marked moments and projection from the same signed witnesses. -/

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
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Law[" n "," p "," x "]" => cirPhysicalStateLaw hν hr hT n p x
local notation "Market[" n "," h "]" => @cirWeakMarketValue T (n+1) h

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Dir[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "U[" n "]" => (cirFactorDirections T × Dir[n] × Dir[n])
local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
local notation "Signed[" n "]" => @IsCIRSignedPerturbedState ν rate T hν hr hT ι₀ ι₁ n

theorem IsCIRSignedPerturbedState.projection (n : ℕ) (hs : 2 ≤ n+1)
    (a ξ : ℝ) (q c : B) (P : Eqn) (stationary : Bool) (R : ℝ) (p : ℝ → ℝ → ℝ)
    (h : Mark[n]) (u : U[n]) (x : X[n]) (w y : Z[n])
    (hp : IsCIRRegularReference ν rate T p)
    (hw : Signed[n] hs a ξ q c P stationary R h u x w y)
    (hx : IsCIRNonnegativeState hν hr hT n x) (hρ : IsCIRProbabilityState hν hr hT n p x) :
    HasCIRMarkedProjection hν hr hT n hs a p h u.2.1 x w y := by
  refine hw.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun l h₃ => h₃.elim fun _ h₄ =>
    h₄.elim fun _ h₅ => h₅.elim fun _ h₆ => h₆.elim fun _ h₇ => h₇.elim fun _ h₈ =>
    h₈.elim fun _ h₉ => h₉.elim fun _ h₁₀ => h₁₀.elim fun _ ho => ?_
  exact IsCIRMarkedObservation.projection hν hr hT n hs a p h u.2.1 x w y m k l hp hx hρ
    ⟨ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.2.2.1⟩

end DufetelleMath.MathematicalFinance
