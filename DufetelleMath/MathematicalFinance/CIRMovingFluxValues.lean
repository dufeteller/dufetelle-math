/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankValues
import DufetelleMath.MathematicalFinance.CIRCurrentRankIdentity
import DufetelleMath.MathematicalFinance.CIRProductPointwise

/-! Pointwise pure and product currents and change of scalar representatives. -/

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

local notation "Price" => IsCIRMovingPriceFlux hν hr j s d
local notation "Mixed" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d
local notation "C[" h "]" => cirMovingReferenceGraph hν hr (j:ℝ) false h
local notation "A" => (ℝ → ℝ)

/-- Identification of the four source coefficients with the moving
variance, drift, transport and corrected derivative. -/
structure IsCIRMovingFluxAt (ν rate : ℝ) (s : CIRMovingSurfaceAt a₀ a₁ r)
    (d : CIRMovingDriftAt B) (q b c k l : ℝ → ℝ) : Prop where
  price : ∀ x, b x = s.a x / 2 * Real.sqrt (rate/ν)
  drift : ∀ x, c x = d.D x * Real.sqrt (rate/ν)
  transport : ∀ x, k x = d.c x
  correction : ∀ x, l x = deriv d.c x + d.c x * q x

def IsCIRMovingPureValues (b c k l p p' w w' : ℝ → ℝ) (f g : H) : Prop :=
  ∀ᵐ z ∂μe, f z = (b z.1*p' z.1 + c z.1*p z.1)*(Real.exp (α*z.2/2)*Real.sqrt z.2) ∧
    g z = (k z.1*w' z.1+l z.1*w z.1)*(Real.exp (α*z.2/2)*Real.sqrt z.2)

def IsCIRMovingProductValues (b c k l p p' w w' : ℝ → ℝ) (u : V) (f g : H) : Prop :=
  ∀ᵐ z ∂μe, let v := Real.sqrt z.2 * S u z
    let x := Real.sqrt (ν/rate) * X u z
    f z = b z.1 * (p z.1*x + p' z.1*v) + c z.1 * (p z.1*v) ∧
    g z = k z.1 * (w z.1*x + w' z.1*v) + l z.1 * (w z.1*v)

local notation "Pure" => IsCIRMovingPureValues (ν:=ν) (rate:=rate) j α
local notation "ProdV" => IsCIRMovingProductValues (ν:=ν) (rate:=rate) j
variable {b c k l p p' w w' a a' e e' : ℝ → ℝ}

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
theorem IsCIRMovingPureValues.congr_price {f g : H} (h : Pure b c k l p p' w w' f g)
    (hp : p =ᵐ[volume] a) (hp' : p' =ᵐ[volume] a')
    (hw : w =ᵐ[volume] e) (hw' : w' =ᵐ[volume] e') :
    Pure b c k l a a' e e' f g := by
  filter_upwards [h,cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hp,
    cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hp',
    cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hw,
    cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hw'] with z hz h₁ h₂ h₃ h₄
  rwa [← h₁,← h₂,← h₃,← h₄]

theorem IsCIRMovingProductValues.congr_price {u : V} {f g : H} (h : ProdV b c k l p p' w w' u f g)
    (hp : p =ᵐ[volume] a) (hp' : p' =ᵐ[volume] a')
    (hw : w =ᵐ[volume] e) (hw' : w' =ᵐ[volume] e') :
    ProdV b c k l a a' e e' u f g := by
  filter_upwards [h,cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hp,
    cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hp',
    cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hw,
    cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hw'] with z hz h₁ h₂ h₃ h₄
  rwa [← h₁,← h₂,← h₃,← h₄]

end DufetelleMath.MathematicalFinance
