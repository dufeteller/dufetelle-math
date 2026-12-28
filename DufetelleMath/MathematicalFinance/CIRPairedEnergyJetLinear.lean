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
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetRows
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

omit [NormedSpace ℝ X] in
private theorem stateLinearPoint (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j])
    (hSmooth₀ : ∀ j x, ContDiff ℝ (n+1 : ℕ) O[false,j,g₀ j x])
    (hSmooth₁ : ∀ j x, ContDiff ℝ n O[true,j,g₁ j x])
    (hCenter₀ : ∀ x j k, cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j x) = g₀ k x)
    (hCenter₁ : ∀ x j k, cirZeroTraceTimeGraph_changeCenter hν hr j k true (g₁ j x) = g₁ k x)
    (hμ : ∀ j : ℤ, μ[false,j] ≤ (1 : ℝ≥0∞) • μ[true,j])
    (hMatch : ∀ x j, (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top (hμ j)).compLpL 2 τ
      (g₁ j x).val.1 = (g₀ j x).val.1) {B : ℝ} (hB : 0 ≤ B)
    (hBound₀ : ∀ x (j : ℤ) (i : Fin ((n+1)+1)), ‖iteratedDeriv i.1 O[false,j,g₀ j x] 0‖ ≤ B * ‖x‖)
    (hBound₁ : ∀ x (j : ℤ) (i : Fin (n+1)), ‖iteratedDeriv i.1 O[true,j,g₁ j x] 0‖ ≤ B * ‖x‖) :
    ∀ x : X, ∃ U : P[n], cirPairedEnergyJetNorm hν hr hT n U ≤ Real.sqrt 2 * B * ‖x‖ ∧
      (∀ (i : Fin ((n+1)+1)) (j : ℤ), W[false,n+1,i,j,U.val.1] =
        E[false,j] (iteratedDeriv i.1 O[false,j,g₀ j x] 0)) ∧
      (∀ (i : Fin (n+1)) (j : ℤ), W[true,n,i,j,U.val.2] =
        E[true,j] (iteratedDeriv i.1 O[true,j,g₁ j x] 0)) := by
    intro x
    have h := exists_cirTwoWeightTimeEnergyPriceSpace_of_orbits hν hr hT n
      (fun j => g₀ j x) (fun j => g₁ j x) (fun j => hSmooth₀ j x) (fun j => hSmooth₁ j x)
      (hCenter₀ x) (hCenter₁ x) hμ (hMatch x) (mul_nonneg hB (norm_nonneg x))
      (hBound₀ x) (hBound₁ x)
    exact ⟨h.choose,h.choose_spec.1.trans_eq (mul_assoc _ _ _).symm,
      h.choose_spec.2⟩

set_option linter.defProp false in
/-- Bounded real-linear state with all the prescribed bandwise coordinates. -/
private noncomputable def cirBoundedLinearStateRaw (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j])
    (hLin₀ : ∀ j, IsLinearMap ℝ (g₀ j)) (hLin₁ : ∀ j, IsLinearMap ℝ (g₁ j))
    (hSmooth₀ : ∀ j x, ContDiff ℝ (n+1 : ℕ) O[false,j,g₀ j x])
    (hSmooth₁ : ∀ j x, ContDiff ℝ n O[true,j,g₁ j x])
    (hCenter₀ : ∀ x j k, cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j x) = g₀ k x)
    (hCenter₁ : ∀ x j k, cirZeroTraceTimeGraph_changeCenter hν hr j k true (g₁ j x) = g₁ k x)
    (hμ : ∀ j : ℤ, μ[false,j] ≤ (1 : ℝ≥0∞) • μ[true,j])
    (hMatch : ∀ x j, (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top (hμ j)).compLpL 2 τ
      (g₁ j x).val.1 = (g₀ j x).val.1) {B : ℝ} (hB : 0 ≤ B)
    (hBound₀ : ∀ x (j : ℤ) (i : Fin ((n+1)+1)), ‖iteratedDeriv i.1 O[false,j,g₀ j x] 0‖ ≤ B * ‖x‖)
    (hBound₁ : ∀ x (j : ℤ) (i : Fin (n+1)), ‖iteratedDeriv i.1 O[true,j,g₁ j x] 0‖ ≤ B * ‖x‖) :=
  cirLinearOrbitRows hν hr hT n g₀ g₁ hLin₀ hLin₁ hSmooth₀ hSmooth₁ hB
    (stateLinearPoint hν hr hT n g₀ g₁ hSmooth₀ hSmooth₁ hCenter₀ hCenter₁ hμ hMatch hB hBound₀ hBound₁)

/-- Compatible linear orbits with the common local bounds assemble into one continuous
linear operator on the two-weight physical price space, with the full trace coordinates. -/
theorem exists_cirTwoWeightTimeEnergyPriceSpace_linear_of_orbits (n : ℕ)
    (g₀ : ∀ j : ℤ, X → Z[false,j]) (g₁ : ∀ j : ℤ, X → Z[true,j])
    (hLin₀ : ∀ j, IsLinearMap ℝ (g₀ j)) (hLin₁ : ∀ j, IsLinearMap ℝ (g₁ j))
    (hSmooth₀ : ∀ j x, ContDiff ℝ (n+1 : ℕ) O[false,j,g₀ j x])
    (hSmooth₁ : ∀ j x, ContDiff ℝ n O[true,j,g₁ j x])
    (hCenter₀ : ∀ x j k, cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j x) = g₀ k x)
    (hCenter₁ : ∀ x j k, cirZeroTraceTimeGraph_changeCenter hν hr j k true (g₁ j x) = g₁ k x)
    (hμ : ∀ j : ℤ, μ[false,j] ≤ (1 : ℝ≥0∞) • μ[true,j])
    (hMatch : ∀ x j, (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top (hμ j)).compLpL 2 τ
      (g₁ j x).val.1 = (g₀ j x).val.1) {B : ℝ} (hB : 0 ≤ B)
    (hBound₀ : ∀ x (j : ℤ) (i : Fin ((n+1)+1)), ‖iteratedDeriv i.1 O[false,j,g₀ j x] 0‖ ≤ B * ‖x‖)
    (hBound₁ : ∀ x (j : ℤ) (i : Fin (n+1)), ‖iteratedDeriv i.1 O[true,j,g₁ j x] 0‖ ≤ B * ‖x‖) :
    HasLinearCIRPairedEnergyJet hν hr hT n g₀ g₁ B := by
  have h := cirBoundedLinearStateRaw hν hr hT n g₀ g₁ hLin₀ hLin₁ hSmooth₀ hSmooth₁
    hCenter₀ hCenter₁ hμ hMatch hB hBound₀ hBound₁
  -- These types only differ by the extracted proof arguments in the jet dictionaries.
  -- The alias and raw operator have definitionally equal inherited instances.
  -- Compare them in the kernel to avoid expanding the entire weighted product in the elaborator.
  -- The resulting proof term is just the previously constructed witness h.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `h
    let obtained ← Lean.instantiateMVars (← Lean.Meta.inferType proof)
    let target ← Lean.instantiateMVars goal
    unless Lean.Kernel.isDefEqGuarded (← Lean.getEnv) (← Lean.getLCtx) obtained target do
      throwError "The bounded operator does not have the requested coordinates"
    return proof

end DufetelleMath.MathematicalFinance
