/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxValues

/-! The two pure rank inputs agree with the projected factor moment and its derivative. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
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

local notation "Pure" => IsCIRMovingPureValues (ν:=ν) (rate:=rate) j α
local notation "ProdV" => IsCIRMovingProductValues (ν:=ν) (rate:=rate) j
variable {b c k l p w q : ℝ → ℝ}
local notation "Coeff" => IsCIRMovingFluxAt ν rate s d q b c k l
local notation "K" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).2 1
local notation "ω" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "η" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if (false : Bool) then 1+y else 1))
local notation "W" => (Lp ℝ 2 ω : Type)
local notation "Rank" => IsCIRMovingRankValues hν hr j s d α q

theorem cirMovingPureValues_rank (h : Coeff)
    (u : V) (f g : H) (m m' a a' v v' y y' : W)
    (hk : K u = a-m) (hx : Kx u = a'-m')
    (hv : ∀ᵐ z ∂volume, v z = a z-m z ∧ y z = (1/2:ℝ)*(a z-m z))
    (hv' : ∀ᵐ z ∂volume, v' z = a' z-m' z ∧ y' z = (1/2:ℝ)*(a' z-m' z))
    (hf : Pure b c k l v v' y y' f g) : Rank u f g := by
  have : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr false
  let hP := Measure.quasiMeasurePreserving_fst (μ := ω) (ν := η)
  have he : ∀ᵐ z ∂μe, v z.1 = K u z.1 ∧ v' z.1 = Kx u z.1 ∧
      y z.1 = K u z.1/2 ∧ y' z.1 = Kx u z.1/2 := by
    rw [hk,hx]
    filter_upwards [cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hv,
      cirEnergyMeasure_ae_of_price ν rate (j:ℝ) false hv',
      hP.ae (Lp.coeFn_sub a m),hP.ae (Lp.coeFn_sub a' m')] with z h₁ h₂ h₃ h₄
    rw [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,Pi.sub_apply,Pi.sub_apply]
    exact ⟨rfl,rfl,by ring,by ring⟩
  constructor
  · filter_upwards [hf,he] with z h₁ h₂
    exact h₁.1.trans (by rw [h.price,h.drift,h₂.1,h₂.2.1])
  · filter_upwards [hf,he] with z h₁ h₂
    exact h₁.2.trans (by rw [h.transport,h.correction,h₂.2.2.1,h₂.2.2.2])

end DufetelleMath.MathematicalFinance
