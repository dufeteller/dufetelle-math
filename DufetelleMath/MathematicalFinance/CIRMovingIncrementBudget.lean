/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentIncrement

/-! Operator estimates uniform in center and time for the variation of the frozen current. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) heavy d
local notation "W" => cirMovingFactorCorrection hν hr (j : ℝ) heavy
local notation "T" => cirMovingAffineDrift hν hr (j : ℝ) heavy d
local notation "F" => cirMovingLocalCurrent hν hr j heavy s ξ d α
local notation "N" => cirEnergyNegativePart (j:ℝ) heavy
local notation "Loc" => HasCIRNegativeMask N (fun (u : V) z => S u z)
local notation "R" => (Real.sqrt (rate/ν)) • M
local notation "C" => Real.sqrt (rate/ν)*cirHardyMultiplierBudget ν rate false
local notation "D₀" => cirMovingPriceMap μe d.smooth_D.continuous.measurable d.abs_D_le
local notation "P₀" => cirMovingFrozenPrice hν hr j heavy s d
local notation "P₁" => cirMovingFrozenValue hν hr j heavy s

variable {ε : ℝ} (v : CIRMovingIncrementAt ε)
local notation "A₀" => cirMovingPriceMap μe (v.hp.sub v.hq) v.diff_bound
local notation "A₁" => cirMovingPriceMap μe v.hx v.x_bound
local notation "A₂" => cirMovingPriceMap μe v.hq v.q_bound
local notation "I" => cirMovingCurrentIncrement hν hr j heavy s ξ d α v

noncomputable def cirMovingIncrementBudget (B a₁ ξ : ℝ) :=
  2 * (a₁/2 + B*C) + a₁/2*C + cirMovingHorizontalBudget hν hr heavy B a₁ ξ

local notation "K" => cirMovingIncrementBudget hν hr heavy B a₁ ξ

theorem norm_cirMovingCurrentIncrement_le (ha : 0 ≤ α) (hb : α ≤ rate/4) :
    ‖I‖ ≤ ε*K := by
  have hp := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μe (v.hp.sub v.hq) v.diff_bound)
    (norm_cirMovingFrozenPrice_le hν hr j heavy s d)
  have hx := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μe v.hx v.x_bound)
    (norm_cirMovingFrozenValue_le hν hr j heavy s)
  have hq := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μe v.hq v.q_bound)
    (norm_cirMovingLocalCurrent_le hν hr j heavy s ξ d α ha hb)
  refine (norm_add_le ((A₀).comp P₀ + (A₁).comp P₁) ((A₂).comp F)).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hp hx)) hq).trans_eq ?_)
  unfold cirMovingIncrementBudget
  ring

theorem norm_cirMovingPriceTest_le (u : V) :
    ‖X u + U u‖ ≤ (1+B*C)*‖u‖ := by
  have hB := (abs_nonneg _).trans (d.bound_score 0)
  have hx := (X).le_of_opNorm_le (norm_cirClosedEnergyGraph_component_op_le 1) u
  have hu := norm_cirMovingPriceCorrection_le hν hr (j:ℝ) heavy d u
  have hm := (M).le_of_opNorm_le (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j:ℝ) heavy false) u
  refine (norm_add_le _ _).trans ((add_le_add hx
    (hu.trans (mul_le_mul_of_nonneg_left hm (by positivity)))).trans_eq ?_)
  unfold cirHardyMultiplierBudget
  ring

end DufetelleMath.MathematicalFinance
