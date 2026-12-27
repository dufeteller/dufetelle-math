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
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetOperator
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetProjections
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetAssembly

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "H[" b "," j "]" => cirClosedEnergyGraph_component ν rate μ[b,j] 0
local notation "G[" b "," j "]" => timeContinuousImageGraph hT (H[b,j])
local notation "A[" b "," n "]" => cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT b n
local notation "D[" b "," n "]" => cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT b n

/-- Bounded linear reconstruction with the full bandwise trace and weak derivatives. -/
abbrev HasLinearCIRPairedEnergyJet (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j]) (B : ℝ) : Prop :=
  ∃ S, IsCIRJetLinearSolution hν hr hT n g₀ g₁ B S

/-- Expose the continuous linear map together with its coordinate identities. -/
theorem exists_isCIRJetLinearSolution (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j]) (B : ℝ)
    (h : HasLinearCIRPairedEnergyJet hν hr hT n g₀ g₁ B) :
    ∃ S, IsCIRJetLinearSolution hν hr hT n g₀ g₁ B S := h

section

attribute [local instance] cirUniformTimeEnergyGraphGroup cirUniformTimeEnergyGraphSpace

local notation "μ₀[" b "]" => fun j : ℤ => cirEnergyMeasure ν rate (j : ℝ) b
local notation "S₀[" b "]" => fun j : ℤ => cirClosedEnergyGraph_component ν rate ((μ₀[b]) j) 0
local notation "M₀[" b "," j "]" => timeContinuousImageGraph hT ((S₀[b]) j)
local notation "G₀[" b "]" => fun j : ℤ => (M₀[b,j] : Type)

set_option linter.defProp false in
private noncomputable def linearRowLift (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :=
  @exists_linearOperator_of_pairedRows X _ _ (Fin ((n+1)+1)) (Fin (n+1)) ℤ
    G₀[false] G₀[true]
    _ _ (A[false,n+1]) (D[false,n+1]) (A[true,n]) (D[true,n])
    (fun j => (M₀[false,j]).normedAddCommGroup) (fun j => (M₀[false,j]).normedSpace)
    (fun j => (M₀[true,j]).normedAddCommGroup) (fun j => (M₀[true,j]).normedSpace)
    (cirTwoWeightTimeEnergyPriceSpace hν hr hT n)
    (cirEnergyJetCoord hν hr hT false (n+1)) (cirEnergyJetCoord hν hr hT true n)
    (isLinearMap_cirEnergyJetCoord hν hr hT false (n+1)) (isLinearMap_cirEnergyJetCoord hν hr hT true n)
    (fun y z => cirWeakEnergyJet_ext hν hr hT false (n+1) (u := y) (v := z))
    (fun y z => cirWeakEnergyJet_ext hν hr hT true n (u := y) (v := z))

end

set_option linter.defProp false in
/-- Linear reconstruction from the two families of trace coordinates. -/
noncomputable def cirLinearOrbitRows (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j])
    (hLin₀ : ∀ j, IsLinearMap ℝ (g₀ j)) (hLin₁ : ∀ j, IsLinearMap ℝ (g₁ j))
    (hSmooth₀ : ∀ j x, ContDiff ℝ (n+1 : ℕ) O[false,j,g₀ j x])
    (hSmooth₁ : ∀ j x, ContDiff ℝ n O[true,j,g₁ j x])
    {B : ℝ} (hB : 0 ≤ B) :=
  linearRowLift hν hr hT X n
    (fun i j x => E[false,j] (iteratedDeriv i.1 O[false,j,g₀ j x] 0))
    (fun i j x => E[true,j] (iteratedDeriv i.1 O[true,j,g₁ j x] 0))
    (fun i j => isLinearMap_cirJetTrace_iteratedDeriv hν hr hT false (n+1) j
      (g₀ j) (hLin₀ j) (hSmooth₀ j) i)
    (fun i j => isLinearMap_cirJetTrace_iteratedDeriv hν hr hT true n j
      (g₁ j) (hLin₁ j) (hSmooth₁ j) i)
    (K := Real.sqrt 2 * B) (mul_nonneg (Real.sqrt_nonneg _) hB)

end DufetelleMath.MathematicalFinance
