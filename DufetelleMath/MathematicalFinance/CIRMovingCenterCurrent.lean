/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterGradient

/-! Transport of both physical local currents and the time potential. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ)
  (b : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) b)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i:ℝ) b
local notation "H[" i "]" => (Lp ℝ 2 (μ[i]) : Type)
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate (μ[i]) : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 0
local notation "X[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 1
local notation "Y[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 2
local notation "M[" i "]" => cirClosedEnergyGraph_hardyMul hν hr (i:ℝ) b false
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr (j:ℝ) (k:ℝ) b
local notation "Q" => cirEnergyGraph_changeCenterTestAdjoint hν hr (j:ℝ) (k:ℝ) b
local notation "W" => cirPriceShiftWeight (j:ℝ) ((k:ℝ)-j)
local notation "ac" => Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr (k:ℝ) (j:ℝ) b)
local notation "co" => cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr (j:ℝ) (k:ℝ) b

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) {d e : CIRMovingDriftAt B} (α : ℝ)
local notation "F[" i "," d "]" => cirMovingLocalCurrent hν hr i b s ξ d α
local notation "G[" i "]" => cirMovingClosedVerticalGradient hν hr (i:ℝ) b α
local notation "A[" i "," d "]" => cirMovingLocalForm hν hr i b s ξ d α
local notation "N[" i "]" => cirMovingTailPotential hν hr (i:ℝ) b

theorem cirMovingVertical_changeCenter (u : V[j]) :
    G[k] (P u) =ᵐ[μ[j]] G[j] u := by
  filter_upwards [cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) b α u,
    (ac).ae_le (cirMovingClosedVerticalGradient_ae hν hr (k:ℝ) b α (P u)),
    (ac).ae_eq (co 2 u),(ac).ae_eq (co 0 u)] with z h₀ h₁ hY hS
  rw [h₀,h₁,hY,hS]

theorem cirMovingLocalCurrent_changeCenter (hd : CIRMovingRelatedDrifts j k d e) (u : V[j]) :
    F[k,e] (P u) =ᵐ[μ[j]] F[j,d] u := by
  let : ∀ (i : ℤ) (w : Bool), IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) w) :=
    fun i w => cirEnergyMeasure_locallyFinite ν₀ hr (i:ℝ) w
  filter_upwards [cirMovingLocalCurrent_ae hν hr j s ξ d α b u,
    (ac).ae_le (cirMovingLocalCurrent_ae hν hr k s ξ e α b (P u)),
    (ac).ae_eq (co 0 u),(ac).ae_eq (co 1 u),cirMovingVertical_changeCenter hν hr j k b α u]
      with z h₀ h₁ hS hX hG
  rw [h₀,h₁,hS,hX,hG,hd.drift,hd.cross]

theorem cirMovingLocalForm_changeCenter (hd : CIRMovingRelatedDrifts j k d e) (u : V[j]) (v : V[k]) :
    A[k,e] (P u) v = A[j,d] u (Q v) := by
  have hx := cirMovingCenter_inner hν hr j k b _ _ _ _
    (cirMovingLocalCurrent_changeCenter hν hr j k b s ξ α hd u)
    (cirMovingCenterTest_horizontal hν hr j k b hd v)
  have hy := cirMovingCenter_inner hν hr j k b _ _ _ _
    (cirMovingVertical_changeCenter hν hr j k b α u)
    (cirMovingCenterTest_vertical hν hr j k b α v)
  rw [cirMovingLocalForm_apply,cirMovingLocalForm_apply,hx,hy]

theorem cirMovingTailPotential_changeCenter (u : V[j]) (v : V[k]) :
    N[k] (P u) v = N[j] u (Q v) := by
  have hu : M[k] (P u) =ᵐ[μ[j]] M[j] u := by
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) b false u,
      (ac).ae_le (cirClosedEnergyGraph_hardyMul_ae hν hr (k:ℝ) b false (P u)),
      (ac).ae_eq (co 0 u)] with z h₀ h₁ h
    rw [h₀,h₁,h]
  have hv : M[j] (Q v) =ᵐ[μ[j]] fun z => W z.1 * M[k] v z := by
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) b false (Q v),
      (ac).ae_le (cirClosedEnergyGraph_hardyMul_ae hν hr (k:ℝ) b false v),
      cirMovingCenterTest_state hν hr j k b v] with z h₀ h₁ h
    rw [h₀,h₁,h,mul_left_comm]
  exact cirMovingCenter_inner hν hr j k b _ _ _ _ hu hv

end DufetelleMath.MathematicalFinance
