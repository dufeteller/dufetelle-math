/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftState
import DufetelleMath.MathematicalFinance.CIRMovingShiftTest
import DufetelleMath.MathematicalFinance.CIRMovingCurrentRestriction

/-! The local form, including the affine price drift, and the time potential intertwine price translation. -/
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
  (j : ℤ) (h : ℝ) (b : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) b)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) b false
local notation "P" => cirClosedEnergyGraph_priceShift ν₀ hr (j:ℝ) h b
local notation "Q" => cirClosedEnergyGraph_priceShiftAdjoint hν hr (j:ℝ) h b
local notation "D" => cirClosedEnergyGraph_priceShiftDual hν hr (j:ℝ) h b
local notation "L" => cirPriceShiftLp (E := ℝ) ν₀ hr (j:ℝ) h b
local notation "W" => cirPriceShiftWeight (j:ℝ) h
local notation "U[" d "]" => cirMovingPriceCorrection hν hr (j:ℝ) b d
local notation "Z" => cirMovingFactorCorrection hν hr (j:ℝ) b
local notation "G[" a "]" => cirMovingClosedVerticalGradient hν hr (j:ℝ) b a
local notation "co" => cirClosedEnergyGraph_priceShift_component_ae ν₀ hr (j:ℝ) h b
local notation "adj" => cirClosedEnergyGraph_priceShiftAdjoint_component_ae hν hr (j:ℝ) h b
local notation "ac" => quasiMeasurePreserving_cirPriceShift ν₀ hr (j:ℝ) h b

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)

local notation "F[" a "," e "]" => cirMovingLocalCurrent hν hr j b a ξ e α
local notation "A[" a "," e "]" => cirMovingLocalForm hν hr j b a ξ e α
local notation "N" => cirMovingTailPotential hν hr (j:ℝ) b

theorem cirMovingLocalCurrent_priceShift (u : V) :
    F[s.priceShift h,d.priceShift j h] (P u) = L (F[s,d] u) := by
  let : ∀ (i : ℤ) (w : Bool), IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) w) :=
    fun i w => cirEnergyMeasure_locallyFinite ν₀ hr (i:ℝ) w
  have hg : G[α] (P u) =ᵐ[μ] fun z => G[α] u (z.1+h,z.2) := by
    rw [cirMovingShift_vertical_state]
    exact cirPriceShiftLp_ae ν₀ hr (j:ℝ) h b _
  apply Lp.ext
  filter_upwards [cirMovingLocalCurrent_ae hν hr j (s.priceShift h) ξ (d.priceShift j h) α b (P u),
    cirPriceShiftLp_ae ν₀ hr (j:ℝ) h b (F[s,d] u),
    cirMovingShift_forward hν hr (j:ℝ) h b (cirMovingLocalCurrent_ae hν hr j s ξ d α b u),
    co 0 u,co 1 u,hg] with z h₀ h₁ h₂ hS hX hG
  rw [h₀,h₁,h₂,hS,hX,hG]
  rfl

theorem cirMovingLocalForm_priceShift (u v : V) :
    A[s,d] u (Q v) = A[s.priceShift h,d.priceShift j h] (P u) v := by
  have hx := cirMovingShift_inner hν hr (j:ℝ) h b (F[s,d] u) _ _
    (cirMovingShift_horizontal hν hr (j:ℝ) h b d v)
  have hy := cirMovingShift_inner hν hr (j:ℝ) h b (G[α] u) _ _
    (cirMovingShift_vertical hν hr (j:ℝ) h b α v)
  rw [cirMovingLocalForm_apply,cirMovingLocalForm_apply,hx,hy,cirMovingLocalCurrent_priceShift,
    cirMovingShift_vertical_state]

theorem cirMovingTailPotential_priceShift (u v : V) :
    N u (Q v) = N (P u) v := by
  have hv : M (Q v) =ᵐ[μ] fun z => W z.1 * M v (z.1-h,z.2) := by
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) b false (Q v),
      cirMovingShift_back hν hr (j:ℝ) h b (cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) b false v),
      cirMovingShift_state hν hr (j:ℝ) h b v] with z h₀ h₁ hs
    rw [h₀,h₁,hs,mul_left_comm]
  change inner ℝ (M u) (M (Q v)) = inner ℝ (M (P u)) (M v)
  rw [cirMovingShift_hardy]
  exact cirMovingShift_inner hν hr (j:ℝ) h b _ _ _ hv

end DufetelleMath.MathematicalFinance
