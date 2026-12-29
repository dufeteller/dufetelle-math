/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenPriceBounds

/-! Frozen recalibration currents for the two scalar increments in the moving norm. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

structure CIRMovingIncrementAt (ε : ℝ) where
  p : ℝ → ℝ
  q : ℝ → ℝ
  hp : Measurable p
  hq : Measurable q
  hx : Measurable (deriv p)
  p_bound : ∀ x, |p x| ≤ ε
  q_bound : ∀ x, |q x| ≤ ε
  x_bound : ∀ x, |deriv p x| ≤ ε

theorem CIRMovingIncrementAt.nonneg {ε : ℝ} (v : CIRMovingIncrementAt ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (v.p_bound 0)

theorem CIRMovingIncrementAt.diff_bound {ε : ℝ} (v : CIRMovingIncrementAt ε) (x : ℝ) :
    |v.p x - v.q x| ≤ ε+ε :=
  (abs_sub ..).trans (add_le_add (v.p_bound x) (v.q_bound x))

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

/-- The price increment acts on the price part and the square-root increment
on the remaining covariance part. The product derivative adds the value term. -/
noncomputable def cirMovingCurrentIncrement : V →L[ℝ] H :=
  (A₀).comp P₀ + (A₁).comp P₁ + (A₂).comp F

local notation "I" => cirMovingCurrentIncrement hν hr j heavy s ξ d α v

theorem cirMovingCurrentIncrement_ae (u : V) :
    I u =ᵐ[μe] fun z => v.p z.1 * P₀ u z + deriv v.p z.1 * P₁ u z +
      v.q z.1 * (F u z - P₀ u z) := by
  let f := (A₀) (P₀ u)
  let g := (A₁) (P₁ u)
  let h := (A₂) (F u)
  change f + g + h =ᵐ[μe] _
  filter_upwards [Lp.coeFn_add (f+g) h,Lp.coeFn_add f g,
    cirMovingPriceMap_ae μe (v.hp.sub v.hq) v.diff_bound (P₀ u),
    cirMovingPriceMap_ae μe v.hx v.x_bound (P₁ u),
    cirMovingPriceMap_ae μe v.hq v.q_bound (F u)] with z hu ha hf hg hh
  change f z = _ at hf
  change g z = _ at hg
  change h z = _ at hh
  rw [hu,Pi.add_apply,ha,Pi.add_apply,hf,hg,hh,Pi.sub_apply]
  ring

theorem cirMovingCurrentIncrement_mask : Loc I := by
  have hp : Loc (fun u => (A₀) (P₀ u)) :=
    (cirMovingFrozenPrice_mask hν hr j heavy s d).mul (fun z => v.p z.1 - v.q z.1)
      (fun u => cirMovingPriceMap_ae μe (v.hp.sub v.hq) v.diff_bound (P₀ u))
  have hx : Loc (fun u => (A₁) (P₁ u)) :=
    (cirMovingFrozenValue_mask hν hr j heavy s).mul (fun z => deriv v.p z.1)
      (fun u => cirMovingPriceMap_ae μe v.hx v.x_bound (P₁ u))
  have hq : Loc (fun u => (A₂) (F u)) :=
    (cirMovingLocalCurrent_mask hν hr j heavy s ξ d α).mul (fun z => v.q z.1)
      (fun u => cirMovingPriceMap_ae μe v.hq v.q_bound (F u))
  exact (hp.add hx).add hq

end DufetelleMath.MathematicalFinance
