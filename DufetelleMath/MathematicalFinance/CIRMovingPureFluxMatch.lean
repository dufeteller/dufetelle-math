/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxValues
import DufetelleMath.MathematicalFinance.CIRMovingReferenceOrbit

/-! Realize the pure values on the exponential reference with its exact price and mixed fluxes. -/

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

local notation "Pure" => IsCIRMovingPureValues (ν:=ν) (rate:=rate) j α
local notation "ProdV" => IsCIRMovingProductValues (ν:=ν) (rate:=rate) j
variable {b c k l p w q : ℝ → ℝ}
local notation "Coeff" => IsCIRMovingFluxAt ν rate s d q b c k l

theorem cirMovingPureValues_flux (hb : α ≤ rate/4) (h : Coeff)
    (f g : H) (hv : Pure b c k l p (deriv p) w (deriv w) f g) :
    Price p C[hb] f ∧ Mixed w q C[hb] g := by
  have hX := cirMovingReferenceGraph_horizontal hν hr (j:ℝ) false hb
  have hS := cirMovingReferenceGraph_state hν hr (j:ℝ) false hb
  have hx : X C[hb] =ᵐ[μe] (0 : (ℝ × ℝ) → ℝ) := by
    rw [hX]
    exact Lp.coeFn_zero ℝ 2 μe
  constructor
  · filter_upwards [hv,hx,hS,cirMovingFrozenPrice_ae hν hr j false s d C[hb],
      cirMovingFrozenValue_ae hν hr j false s C[hb]] with z hz he hs hf hg
    have hm : Real.sqrt (rate*z.2/ν) = δ * Real.sqrt z.2 := by
      rw [← Real.sqrt_mul (div_pos hr (zero_lt_one.trans hν)).le,show rate/ν*z.2 = rate*z.2/ν by ring]
    rw [hz.1,hf,hg,he,hs,hm,h.price,h.drift,Pi.zero_apply]
    ring
  · filter_upwards [hv,hx,hS] with z hz he hs
    rw [hz.2,he,hs,h.transport,h.correction,Pi.zero_apply]
    ring

end DufetelleMath.MathematicalFinance
