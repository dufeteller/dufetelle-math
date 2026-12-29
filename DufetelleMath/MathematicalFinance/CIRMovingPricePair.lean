/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentIncrement

/-! The price component and the remaining horizontal mixed term in the frozen increment. -/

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
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

variable {ε : ℝ} (m : CIRMovingIncrementAt ε)
local notation "I" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "A" => cirMovingPriceMap μe m.hq m.q_bound

def IsCIRMovingPriceFlux (p : ℝ → ℝ) (u : V) (f : H) : Prop :=
  f =ᵐ[μe] fun z => p z.1 * P₀ u z + deriv p z.1 * P₁ u z

theorem cirMovingMixedMultiplier_ae (u : V) :
    A (F u-P₀ u) =ᵐ[μe] fun z => m.q z.1 * (F u z-P₀ u z) := by
  filter_upwards [cirMovingPriceMap_ae μe m.hq m.q_bound (F u-P₀ u),
    Lp.coeFn_sub (F u) (P₀ u)] with z h h'
  rw [h,h',Pi.sub_apply]

theorem cirMovingCurrentIncrement_pair (u : V) (f : H)
    (hf : IsCIRMovingPriceFlux hν hr j s d m.p u f) :
    I u = f + A (F u-P₀ u) := by
  apply Lp.ext
  filter_upwards [cirMovingCurrentIncrement_ae hν hr j false s ξ d α m u,
    Lp.coeFn_add f (A (F u-P₀ u)),cirMovingMixedMultiplier_ae hν hr j s ξ d α m u,
    hf] with z h h₁ h₂ h₃
  rw [h,h₁,Pi.add_apply,h₂,h₃]

end DufetelleMath.MathematicalFinance
