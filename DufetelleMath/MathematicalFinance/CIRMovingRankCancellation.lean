/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankValues
import DufetelleMath.MathematicalFinance.CIRMovingSignedBalance

/-! Cancellation of the rank feedback with the pure moment source in the signed balance. -/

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
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
variable {ε : ℝ} (m : CIRMovingIncrementAt ε) (t : ℝ)
local notation "α" => (R-L*t)
variable (hb : cirMovingPrincipalRadius hν hr a₀ a₁ r -
  cirMovingCommonSpeed hν hr a₀ a₁ r B ξ * t ≤ rate/4)
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "E" => cirMovingLocalForm hν hr j false s ξ d α
local notation "I" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "C" => cirMovingReferenceGraph hν hr (j:ℝ) false hb
local notation "Price" => IsCIRMovingPriceFlux hν hr j s d
local notation "Mixed" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d

local notation "Lo" => cirMovingPhysicalRankLoad hν hr (j:ℝ) false s d α hb

theorem cirMovingRankCancellation (ha : 0 ≤ α) {q : ℝ → ℝ} {Q : ℝ} (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x) (hQ : ∀ x, |q x| ≤ Q)
    (x u : V) (w : V →L[ℝ] ℝ) (f g f₁ g₁ : H)
    (h₁ : IsCIRMovingRankValues hν hr j s d α q u f₁ g₁)
    (h : ∀ v : V, w v + E x v + L/2*P x v - Lo u v =
      -(⟪f+f₁,X v + U v⟫_ℝ + ⟪g+g₁,Z v⟫_ℝ)) :
    IsCIRMovingSignedBalance hν hr j s ξ d t x w f g := by
  intro v
  have he := cirMovingRankPair_exchange hν hr j s d α ha hb hq hl hQ u f₁ g₁
    (cirMovingRankValues_price hν hr j s d α ha u f₁ g₁ h₁)
    (cirMovingRankValues_mixed hν hr j s d α ha u f₁ g₁ h₁) v
  have hx := h v
  rw [inner_add_left,inner_add_left,← he] at hx
  linarith only [hx]

end DufetelleMath.MathematicalFinance
