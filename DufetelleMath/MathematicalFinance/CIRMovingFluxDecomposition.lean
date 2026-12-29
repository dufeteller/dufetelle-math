/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankFluxMatch
import DufetelleMath.MathematicalFinance.CIRMovingFluxSum

/-! A pointwise decomposition that retains both components of the signed source. -/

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

/-- Signed source at one date. The last coordinate in the sum uses the
centered physical deviation, while the other increments act on the total state. -/
def IsCIRMovingFluxDecomposition (hb : α ≤ rate/4) (q w y : A)
    (x u : V) (f : H × H) : Prop :=
  ∃ center pure product rank : H × H, f = -(center+(pure+product)+rank) ∧
    Price (fun _ => 1) C[hb] center.1 ∧ Mixed (fun _ => 1) q C[hb] center.2 ∧
    Price w (C[hb]+x) (pure+product).1 ∧ Mixed y q (C[hb]+x) (pure+product).2 ∧
    IsCIRMovingRankValues hν hr j s d α q u rank.1 rank.2

end DufetelleMath.MathematicalFinance
