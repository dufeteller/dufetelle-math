/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPureFluxMatch
import DufetelleMath.MathematicalFinance.CIRMovingProductFluxMatch

/-! Pure and product fluxes combine on the exact moving total state. -/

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

theorem cirMovingFluxPair_add {u v : V} {f g f' g' : H}
    (hf : Price p u f) (hg : Mixed w q u g)
    (hf' : Price p v f') (hg' : Mixed w q v g') :
    Price p (u+v) (f+f') ∧ Mixed w q (u+v) (g+g') := by
  constructor
  · unfold IsCIRMovingPriceFlux
    rw [map_add,map_add]
    filter_upwards [Lp.coeFn_add f f',hf,hf',Lp.coeFn_add (P₀ u) (P₀ v),
      Lp.coeFn_add (P₁ u) (P₁ v)] with z h h₁ h₂ h₃ h₄
    rw [h,Pi.add_apply,h₁,h₂,h₃,h₄,Pi.add_apply,Pi.add_apply]
    ring
  · unfold IsCIRMovingMixedFlux
    rw [map_add,map_add]
    filter_upwards [Lp.coeFn_add g g',hg,hg',Lp.coeFn_add (X u) (X v),
      Lp.coeFn_add (S u) (S v)] with z h h₁ h₂ h₃ h₄
    rw [h,Pi.add_apply,h₁,h₂,h₃,h₄,Pi.add_apply,Pi.add_apply]
    ring

theorem cirMovingFluxPair_total (hb : α ≤ rate/4) (h : Coeff)
    (u : V) (f g f' g' : H)
    (hf : Pure b c k l p (deriv p) w (deriv w) f g)
    (hg : ProdV b c k l p (deriv p) w (deriv w) u f' g') :
    Price p (C[hb]+u) (f+f') ∧ Mixed w q (C[hb]+u) (g+g') := by
  have he := cirMovingPureValues_flux hν hr j s d α hb h f g hf
  have he' := cirMovingProductValues_flux hν hr j s d h u f' g' hg
  exact cirMovingFluxPair_add hν hr j s d he.1 he.2 he'.1 he'.2

end DufetelleMath.MathematicalFinance
