/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingIncrementBudget

/-! The local frozen form preserves nonnegative data under a quantitative tolerance. -/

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
local notation "E" => cirMovingLocalForm hν hr j heavy s ξ d α
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) heavy
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "K" => cirMovingIncrementBudget hν hr heavy B a₁ ξ

/-- Local equation of the total conjugated density, with the two
multipliers held fixed. This form does not include moment feedback. -/
noncomputable def cirMovingFrozenForm : V →L[ℝ] V →L[ℝ] ℝ :=
  E + (L/2) • P + cirEnergyFluxForm I 0 (X+U) 0

local notation "A" => cirMovingFrozenForm hν hr j heavy s ξ d α v

theorem cirMovingFrozenForm_apply (u w : V) :
    A u w = (E + (L/2) • P) u w + ⟪I u,X w + U w⟫_ℝ := by
  exact congrArg (fun y : ℝ => (E + (L/2) • P) u w + y)
    ((congrArg (⟪I u,X w + U w⟫_ℝ + ·) (show ⟪(0:H),0⟫_ℝ = 0 by rw [inner_zero_right])).trans (add_zero _))

theorem cirMovingFrozenForm_negativePart (u : V) :
    A u (N u) = -A (N u) (N u) := by
  have he := (cirMovingCurrentIncrement_mask hν hr j heavy s ξ d α v).inner
    ((cirMovingComponent_mask (ν := ν) (rate := rate) j heavy 1).add
      (cirMovingPriceCorrection_mask hν hr j heavy d)) u
  rw [cirMovingFrozenForm_apply,cirMovingFrozenForm_apply,
    cirMovingLocalWithPotential_negativePart,he]
  ring

theorem cirMovingFrozenForm_garding (ha : 0 ≤ α) (hb : α ≤ rate/4) (hξ : 0 < ξ)
    (ht : ε*K*(1+B*C) ≤ κ/4) (u : V) :
    κ/4*‖u‖^2 ≤ A u u + β*‖S u‖^2 := by
  have hi := (I).le_of_opNorm_le (norm_cirMovingCurrentIncrement_le hν hr j heavy s ξ d α v ha hb) u
  have hx := norm_cirMovingPriceTest_le hν hr j heavy d u
  have he : |⟪I u,X u + U u⟫_ℝ| ≤ κ/4*‖u‖^2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hi hx (norm_nonneg _)
      ((norm_nonneg _).trans hi)).trans ((show ε*K*‖u‖*((1+B*C)*‖u‖) = ε*K*(1+B*C)*‖u‖^2 by ring).trans_le
        (mul_le_mul_of_nonneg_right ht (sq_nonneg _))))
  rw [cirMovingFrozenForm_apply]
  linarith only [(abs_le.mp he).1,cirMovingLocalForm_uniform hν hr j heavy s ξ d α ha hb hξ u]

end DufetelleMath.MathematicalFinance
