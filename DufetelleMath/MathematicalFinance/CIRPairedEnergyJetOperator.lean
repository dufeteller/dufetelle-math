/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightTimeEnergyPriceSpace
import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightPriceJets
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetLinearity
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetExt

/-! Assemble compatible smooth physical solutions in the common two-weight time-energy space. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirWeightPriceJetGraphGroup cirWeightPriceJetGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "X[" n "]" => cirWeakEnergyJet hν hr hT false (n+1)
local notation "Y[" n "]" => cirWeakEnergyJet hν hr hT true n
local notation "P[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" b "," j "]" => cirEnergyMeasure ν rate (j : ℝ) b
local notation "Z[" b "," j "]" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) b j
local notation "E[" b "," j "]" => cirJetTrace (ν := ν) (rate := rate) hT b j
local notation "O[" b "," j "," g "]" => cirJetOrbit hν hr b j g
local notation "W[" b "," n "," i "," j "," u "]" => cirEnergyJetCoord hν hr hT b n i j u

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "A[" b "," n "]" => cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT b n
local notation "D[" b "," n "]" => cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT b n

universe u

private structure JetOperatorPresentation (X : Type u) (Y : Type) where
  carrier : Type u
  opNorm : carrier → ℝ
  apply : carrier → X → Y

private noncomputable abbrev normedJetOperators {Y Z : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Submodule ℝ (Y × Z)) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    JetOperatorPresentation X (P : Type) where
  carrier := X →L[ℝ] (P : Type)
  opNorm S := ‖S‖
  apply S x := S x

private noncomputable abbrev pairedJetOperators (n : ℕ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  @normedJetOperators _ _ (A[false,n+1]) (D[false,n+1]) (A[true,n]) (D[true,n])
    (cirTwoWeightTimeEnergyPriceSpace hν hr hT n) X _ _

/-- Bounded real-linear operators into the native compatible two-weight jet space. -/
noncomputable abbrev cirJetLinearOperator (n : ℕ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (pairedJetOperators hν hr hT n X).carrier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The operator norm for the maximum of the two uniform jet norms. -/
noncomputable abbrev cirJetLinearOperatorNorm (n : ℕ) (S : cirJetLinearOperator hν hr hT n X) : ℝ :=
  (pairedJetOperators hν hr hT n X).opNorm S

/-- Evaluate a linear operator, retaining all trace, energy and weak-jet constraints. -/
noncomputable abbrev cirJetLinearOperatorApply (n : ℕ) (S : cirJetLinearOperator hν hr hT n X) (x : X) :
    P[n] :=
  (pairedJetOperators hν hr hT n X).apply S x

/-- A common bounded linear solution with its bandwise derivative and trace data. -/
def IsCIRJetLinearSolution (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j])
    (B : ℝ) (S : cirJetLinearOperator hν hr hT n X) : Prop :=
  cirJetLinearOperatorNorm hν hr hT n S ≤ Real.sqrt 2 * B ∧
  ∀ x, (∀ (i : Fin ((n+1)+1)) (j : ℤ),
    W[false,n+1,i,j,(cirJetLinearOperatorApply hν hr hT n S x).val.1] =
      E[false,j] (iteratedDeriv i.1 O[false,j,g₀ j x] 0)) ∧
    (∀ (i : Fin (n+1)) (j : ℤ), W[true,n,i,j,(cirJetLinearOperatorApply hν hr hT n S x).val.2] =
      E[true,j] (iteratedDeriv i.1 O[true,j,g₁ j x] 0))

end DufetelleMath.MathematicalFinance
