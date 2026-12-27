/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightComplementaryGraphs
import Foundations.Analysis.TriangularEvolutionIntertwining

/-! Assemble the light CIR inverse from the scalar and centered equations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightTwoDiagonalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightTwoDiagonalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "F₀" => (Lp Y₀ 2 τ : Type)
local notation "F₁" => (Lp Y₁ 2 τ : Type)
local notation "p₀" => cirConstantMarginalProjection hν hr j false
local notation "i₀" => (K₀).subtypeL
local notation "r₀" => cirLightMarginalSourceRestriction hν hr j
local notation "l₀" => cirLightMarginalSourceLift hν hr j
local notation "r₁" => cirCenteredFluxSourceRestriction hν hr j false
local notation "l₁" => cirLightCenteredSourceLift hν hr j
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "G₀" => (zeroTraceTimeGraph (μ := τ) J₀ 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) J₁ 0 : Type)

noncomputable local instance cirLightTwoDiagonalScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightTwoDiagonalScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

local notation "U" => cirLightTimeGraphScalarCenteredEquiv (T := T) hν hr j
local notation "S" => cirLightSourceScalarCenteredEquiv (T := T) hν hr j
local notation "P₀" => zeroTraceTimeGraphMap (μ := τ) J J₀ 0 p₀ r₀ (cirLightMarginalMass_projection hν hr j)
local notation "I₁" => cirLightCenteredEvolutionGraphLift (T := T) hν hr j

/-- The diagonal equations and the physical graph decompositions give
an inverse on the full light time graph. -/
theorem isInvertible_cirLightFullEvolution_of_diagonals (A : G →L[ℝ] F)
    (E₀ : G₀ ≃L[ℝ] F₀) (E₁ : G₁ ≃L[ℝ] F₁)
    (h₀ : ((r₀).compLpL 2 τ).comp A = E₀.toContinuousLinearMap.comp P₀)
    (h₁ : A.comp I₁ = ((l₁).compLpL 2 τ).comp E₁.toContinuousLinearMap) :
    A.IsInvertible := by
  have hp : ∀ x : G, (U x).1 = P₀ x := cirLightTimeGraphScalarCenteredEquiv_marginal hν hr j
  have hi : ∀ x : G₁, (U).symm (0,x) = I₁ x := cirLightTimeGraphScalarCenteredEquiv_centered_section hν hr j
  have hq : ∀ y : F, (S y).1 = (r₀).compLpL 2 τ y := cirLightSourceScalarCenteredEquiv_marginal hν hr j
  have hl : ∀ y : F₁, (S ((l₁).compLpL 2 τ y)).2 = y := cirLightSourceScalarCenteredEquiv_centered_section hν hr j
  have hex := exists_splitEvolutionEquiv_of_intertwining U S P₀ I₁ ((r₀).compLpL 2 τ) ((l₁).compLpL 2 τ)
    A E₀ E₁ hp hi hq hl h₀ h₁
  obtain ⟨E,hE,_⟩ := hex
  exact ⟨E,hE⟩

end DufetelleMath.MathematicalFinance
