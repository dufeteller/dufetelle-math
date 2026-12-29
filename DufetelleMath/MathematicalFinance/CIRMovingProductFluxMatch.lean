/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxValues

/-! Realize the bilinear source values on the state with both mixed derivative terms. -/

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

private theorem moving_product_price {r : ℝ} (hr : r ≠ 0) (a b p p' x y u : ℝ) :
    a*r*(p*(r⁻¹*x)+p'*(y*u)) + b*r*(p*(y*u)) =
      p*(a*x+b*(r*y*u))+p'*(a*(r*y*u)) := by
  field_simp
  ring

theorem cirMovingProductValues_flux (h : Coeff)
    (u : V) (f g : H) (hv : ProdV b c k l p (deriv p) w (deriv w) u f g) :
    Price p u f ∧ Mixed w q u g := by
  have hd : Real.sqrt (ν/rate) = δ⁻¹ := by rw [← Real.sqrt_inv,inv_div]
  constructor
  · filter_upwards [hv,cirMovingFrozenPrice_ae hν hr j false s d u,
      cirMovingFrozenValue_ae hν hr j false s u] with z hz hf hg
    have hm : Real.sqrt (rate*z.2/ν) = δ * Real.sqrt z.2 := by
      rw [← Real.sqrt_mul (div_pos hr (zero_lt_one.trans hν)).le,show rate/ν*z.2 = rate*z.2/ν by ring]
    rw [hz.1,hf,hg,hm,h.price,h.drift,hd]
    exact moving_product_price (Real.sqrt_pos.mpr (div_pos hr (zero_lt_one.trans hν))).ne'
      _ _ _ _ _ _ _
  · filter_upwards [hv] with z hz
    rw [hz.2,h.transport,h.correction,hd]
    ring

end DufetelleMath.MathematicalFinance
