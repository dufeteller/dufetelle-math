/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingNegativeForm

/-! Decomposition of the moving horizontal current into price and covariance contributions. -/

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

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)] in
theorem CIRMovingDriftAt.abs_D_le (d : CIRMovingDriftAt B) (x : ℝ) :
    |d.D x| ≤ B :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (d.bound_D x)

local notation "D₀" => cirMovingPriceMap μe d.smooth_D.continuous.measurable d.abs_D_le

/-- Part of the local current multiplied by the price increment. -/
noncomputable def cirMovingFrozenPrice : V →L[ℝ] H :=
  (s.halfMap μe).comp X + (D₀).comp (R)

/-- Part of the local current multiplied by the derivative of the price increment. -/
noncomputable def cirMovingFrozenValue : V →L[ℝ] H :=
  (s.halfMap μe).comp (R)

local notation "P₀" => cirMovingFrozenPrice hν hr j heavy s d
local notation "P₁" => cirMovingFrozenValue hν hr j heavy s

theorem cirMovingRootMass_ae (u : V) :
    (R) u =ᵐ[μe] fun z => Real.sqrt (rate*z.2/ν) * S u z := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (rate/ν)) (M u),
    cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) heavy false u] with z h hM
  change (Real.sqrt (rate/ν) • M u) z = _
  rw [h,Pi.smul_apply,smul_eq_mul,hM]
  change Real.sqrt (rate/ν) * (Real.sqrt z.2 * S u z) = _
  rw [← mul_assoc,← Real.sqrt_mul (div_pos hr (zero_lt_one.trans hν)).le,
    show rate/ν*z.2 = rate*z.2/ν by ring]

theorem cirMovingFrozenPrice_ae (u : V) :
    P₀ u =ᵐ[μe] fun z => s.a z.1/2 * X u z + d.D z.1 * (Real.sqrt (rate*z.2/ν) * S u z) := by
  filter_upwards [Lp.coeFn_add (s.halfMap μe (X u)) (D₀ ((R) u)),
    s.halfMap_ae μe (X u),cirMovingPriceMap_ae μe d.smooth_D.continuous.measurable d.abs_D_le ((R) u),
    cirMovingRootMass_ae hν hr j heavy u] with z h hx hd hM
  exact h.trans (congrArg₂ (·+·) hx (hd.trans (congrArg (d.D z.1 * ·) hM)))

theorem cirMovingFrozenValue_ae (u : V) :
    P₁ u =ᵐ[μe] fun z => s.a z.1/2 * (Real.sqrt (rate*z.2/ν) * S u z) := by
  filter_upwards [s.halfMap_ae μe ((R) u),cirMovingRootMass_ae hν hr j heavy u] with z h hM
  exact h.trans (congrArg (s.a z.1/2 * ·) hM)

end DufetelleMath.MathematicalFinance
