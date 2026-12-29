/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterState
import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift
import DufetelleMath.MathematicalFinance.CIRMovingShiftCoefficients
import DufetelleMath.MathematicalFinance.CIRMovingTestPath

/-! Translation of state gradients and inverse exponential conjugation. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j h : ℝ) (b : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j b)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate j b
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j b false
local notation "P" => cirClosedEnergyGraph_priceShift ν₀ hr j h b
local notation "Q" => cirClosedEnergyGraph_priceShiftAdjoint hν hr j h b
local notation "D" => cirClosedEnergyGraph_priceShiftDual hν hr j h b
local notation "L" => cirPriceShiftLp (E := ℝ) ν₀ hr j h b
local notation "W" => cirPriceShiftWeight j h
local notation "U[" d "]" => cirMovingPriceCorrection hν hr j b d
local notation "Z" => cirMovingFactorCorrection hν hr j b
local notation "G[" a "]" => cirMovingClosedVerticalGradient hν hr j b a
local notation "co" => cirClosedEnergyGraph_priceShift_component_ae ν₀ hr j h b
local notation "adj" => cirClosedEnergyGraph_priceShiftAdjoint_component_ae hν hr j h b
local notation "ac" => quasiMeasurePreserving_cirPriceShift ν₀ hr j h b

omit [IsLocallyFiniteMeasure μ] in
include hν hr in
theorem cirMovingShift_forward {f g : ℝ × ℝ → ℝ} (he : f =ᵐ[μ] g) :
    (fun z => f (z.1+h,z.2)) =ᵐ[μ] fun z => g (z.1+h,z.2) :=
  (ac).ae_eq_comp he

theorem cirMovingShift_vertical_state (α : ℝ) (u : V) :
    G[α] (P u) = L (G[α] u) := by
  apply Lp.ext
  filter_upwards [cirMovingClosedVerticalGradient_ae hν hr j b α (P u),
    cirMovingShift_forward hν hr j h b (cirMovingClosedVerticalGradient_ae hν hr j b α u),
    cirPriceShiftLp_ae ν₀ hr j h b (G[α] u),co 2 u,co 0 u] with z h₀ h₁ h₂ hY hS
  rw [h₀,h₂,h₁,hY,hS]

theorem cirMovingShift_hardy (u : V) :
    M (P u) = L (M u) := by
  apply Lp.ext
  filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j b false (P u),
    cirMovingShift_forward hν hr j h b (cirClosedEnergyGraph_hardyMul_ae hν hr j b false u),
    cirPriceShiftLp_ae ν₀ hr j h b (M u),co 0 u] with z h₀ h₁ h₂ hS
  rw [h₀,h₂,h₁,hS]

theorem cirMovingShift_inverseTilt (α : ℝ) (ha : 0 ≤ α) (u : V) :
    cirEnergyGraph_inverseTilt hν hr j b α ha (P u) =
      P (cirEnergyGraph_inverseTilt hν hr j b α ha u) := by
  apply cirClosedEnergyGraph_state_injective hν hr j b
  apply Lp.ext
  rw [cirEnergyGraph_inverseTilt_state]
  have hu := co 0 (cirEnergyGraph_inverseTilt hν hr j b α ha u)
  rw [cirEnergyGraph_inverseTilt_state] at hu
  filter_upwards [hu,co 0 u,cirPivotInverseTilt_ae hν j b α ha (S (P u)),
    cirMovingShift_forward hν hr j h b (cirPivotInverseTilt_ae hν j b α ha (S u))]
    with z h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂]

end DufetelleMath.MathematicalFinance
