/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates
import DufetelleMath.MathematicalFinance.CIRMovingCenterTest
import DufetelleMath.MathematicalFinance.CIRCenteredProjectionPriceCenter
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! The inverse exponential tilt and the factor-constant projection
are compatible with changes of price band. -/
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

local notation "T[" i "," a "," ha "]" => cirEnergyGraph_inverseTilt hν hr (i:ℝ) b a ha
local notation "C[" i "]" => cirConstantMarginalProjection hν hr (i:ℝ) b

theorem cirMovingCenter_inverseTilt (α : ℝ) (ha : 0 ≤ α) (u : V[j]) :
    T[k,α,ha] (P u) = P (T[j,α,ha] u) := by
  apply cirClosedEnergyGraph_state_injective hν hr (k:ℝ) b
  apply Lp.ext
  rw [cirEnergyGraph_inverseTilt_state]
  have h := co 0 (T[j,α,ha] u)
  rw [cirEnergyGraph_inverseTilt_state] at h
  have hkj := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr (j:ℝ) (k:ℝ) b)
  filter_upwards [h,co 0 u,cirPivotInverseTilt_ae hν (k:ℝ) b α ha (S[k] (P u)),
    hkj.ae_eq (cirPivotInverseTilt_ae hν (j:ℝ) b α ha (S[j] u))] with z h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂]

theorem cirMovingCenter_projection_zero (α : ℝ) (ha : 0 ≤ α) (u : V[j])
    (hu : C[j] (T[j,α,ha] u) = 0) : C[k] (T[k,α,ha] (P u)) = 0 := by
  rw [cirMovingCenter_inverseTilt]
  let w := T[j,α,ha] u
  have hw : cirClosedConstantMeanLift hν hr (j:ℝ) b w = 0 := congrArg Subtype.val hu
  have he := DFunLike.congr_fun (cirClosedConstantMeanLift_comp_changeCenter hν hr (j:ℝ) (k:ℝ) b) w
  apply Subtype.ext
  change cirClosedConstantMeanLift hν hr (k:ℝ) b (P w) = 0
  exact he.trans ((congrArg P hw).trans (map_zero P))

end DufetelleMath.MathematicalFinance
