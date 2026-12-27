/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallIncrementPhysical
import DufetelleMath.MathematicalFinance.CIRPerturbedSignedWitnesses

/-! The jet norm bound of the observed scalar pair in a signed perturbation. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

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
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "Rel[" n "]" => Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop

/-- The state equation and the marked adjoint use the very same pair
of scalar increments. Extract its bound at any larger tolerance. -/
theorem IsCIRSignedPerturbedState.pricingBound (n : ℕ) (hs : 2 ≤ n+1)
    (a ξ : ℝ) (q c : B) (P : Eqn) (stationary : Bool) {R ε : ℝ}
    (hR : R ≤ cirIncrementJetTolerance ε)
    (h : Mark[n]) (u : C[n]) (x : X[n]) (w y : Z[n])
    (hx : IsCIRSignedPerturbedState hν hr hT n hs a ξ q c P stationary R h u x w y) :
    IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε) := by
  have he := hx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hb := he.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact le_trans hb.2.2.2.2.1 hR

end DufetelleMath.MathematicalFinance
