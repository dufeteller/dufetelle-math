/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingIncrementExchange
import DufetelleMath.MathematicalFinance.CIRMovingReferenceExchange
import DufetelleMath.MathematicalFinance.CIRMovingTotalEquation

/-! The signed source balance implies the frozen equation on the full light graph. -/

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

/-- The signed equation in two source coordinates, once the projected rank
part of the source and the rank part of the linear operator have canceled. -/
def IsCIRMovingSignedBalance (x : V) (w : V →L[ℝ] ℝ) (f g : H) : Prop :=
  ∀ v : V, w v + E x v + L/2*P x v = -(⟪f,X v + U v⟫_ℝ + ⟪g,Z v⟫_ℝ)

theorem cirMovingSignedBalance_freeze (ha : 0 ≤ α) (hc : Cov) {q : ℝ → ℝ} {Q N : ℝ}
    (hp : ContDiff ℝ 1 m.q) (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hm : ∀ x, |deriv m.q x| ≤ N)
    (x : V) (w : V →L[ℝ] ℝ) (f₀ g₀ f g : H)
    (h₁ : Price (fun _ => 1) C f₀) (h₂ : Mixed (fun _ => 1) q C g₀)
    (h₃ : Price m.p (C+x) f) (h₄ : Mixed m.q q (C+x) g)
    (he : IsCIRMovingSignedBalance hν hr j s ξ d t x w (f₀+f) (g₀+g)) :
    IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false s d m t hb x w := by
  intro v
  have e₀ := cirMovingReference_exchange hν hr j s ξ d α ha hb hc hq hl hQ f₀ g₀ h₁ h₂ v
  have e₁ := cirMovingIncrement_exchange hν hr j s ξ d α m ha hc hp hq hl hQ hm
    (C+x) f g h₃ h₄ v
  have e := he v
  rw [inner_add_left,inner_add_left] at e
  have e₂ : E (C+x) v = E C v + E x v := by rw [map_add]; rfl
  rw [e₂,← e₀,← e₁]
  linarith only [e]

end DufetelleMath.MathematicalFinance
