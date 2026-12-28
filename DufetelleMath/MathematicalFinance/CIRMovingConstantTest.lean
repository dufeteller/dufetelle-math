/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltMean
import DufetelleMath.MathematicalFinance.CIRMovingMeanTest

/-! No centering assumption on the unknown is needed for the original
gamma marginal to annihilate the entire spatial form. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
  (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j : ℝ) false α ha
local notation "F" => cirMovingHorizontalCurrent hν hr j false s ξ d α ha hb
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "W" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "C" => cirMovingFactorCorrection hν hr (j : ℝ) false
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "E" => cirMovingCorrectedForm hν hr j false s ξ d α ha hb

theorem cirMovingFactorCorrection_light_zero (u : V) : C u = 0 := by
  apply Lp.ext
  filter_upwards [cirMovingFactorCorrection_ae hν hr (j : ℝ) false u,Lp.coeFn_zero ℝ 2 μ]
    with z he hz
  rw [he,hz]
  simp

theorem cirMovingVerticalTest_constant_zero (v : W) :
    Z (T v.val) + C (T v.val) = 0 := by
  rw [cirMovingFactorCorrection_light_zero hν hr j,add_zero,
    cirEnergyGraph_inverseTilt_vertical_test hν hr (j : ℝ) false α ha v.val,
    cirConstantMarginalGraph_factorGradient_zero hν hr (j : ℝ) false v,map_zero]

theorem cirMovingCorrectedForm_light_constantTest_zero
    (hc : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u : V) (v : W) : E u (T v.val) = 0 := by
  have hf := cirMovingHorizontalCurrent_light_gammaMoment_zero hν hr j s ξ d α ha hb hc u
  rw [cirMovingCorrectedForm_apply,cirMovingVerticalTest_constant_zero hν hr j α ha v,
    inner_zero_right,mul_zero,add_zero]
  rw [cirEnergyGraph_inverseTilt_horizontal hν hr (j : ℝ) false α ha v.val,
    cirEnergyGraph_inverseTilt_priceCorrection hν hr (j : ℝ) false α ha d v.val,← map_add]
  rw [cirPivotInverseTilt_symmetric hν (j : ℝ) false α ha (F u)]
  exact cirMovingPriceTest_constant_zero hν hr (j : ℝ) d _ hf v

end DufetelleMath.MathematicalFinance
