/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarginalSource
import DufetelleMath.MathematicalFinance.CIRMovingExtendedCausal
import Foundations.Analysis.ForcedOrbitInverse

/-! Response to arbitrary light loads and prescribed scalar marginal fields. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
attribute [local instance] cirScalarMarginalFixedGroup cirScalarMarginalFixedSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "W" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "Q" => cirConstantMarginalProjection hν hr (j : ℝ) false
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "b" => cirMovingMarginalDamping hν hr a₀ a₁ r B ξ
local notation "U" => (W : Type)
local notation "J₀" => cirScalarMarginalMass hν hr (j:ℝ)
local notation "G₀" => zeroTraceTimeGraph (μ := τ) J₀ 0
local notation "C" => (L/2) • P
local notation "M" => (cirClosedEnergyMarginal hν hr (j:ℝ) false).comp (W).subtypeL

local notation "N" => cirMovingMarginalSource hν hr j s d hT'
local notation "K₀" => cirMovingMarginalSourceBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ

def HasCIRMovingMarginalForcedInverse : Prop :=
  HasForcedOrbitInverse hT J A N K₁ K₀

theorem exists_cirMovingMarginalForcedInverse (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    HasCIRMovingMarginalForcedInverse hν hr j s d hT hT' := by
  let _ : CompleteSpace U := completeSpace_cirConstantMarginalGraph hν hr (j:ℝ) false
  have hex := exists_cirMovingExtendedInverse hν hr j s d hT hT' hξ h
  let E := Classical.choose hex
  have he : IsOrbitEvolution hT J A E := (Classical.choose_spec hex).1
  exact exists_forcedOrbitInverse hT J A N E he
    (cirMovingExtendedInverse_initial_bound hν hr j s d hT hT' hξ h E he)
    (continuous_cirMovingMarginalSource_apply hν hr j s d hT hT' h)
    (norm_cirMovingMarginalSource_le hν hr j s d hT')

end DufetelleMath.MathematicalFinance
