/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankLoad

/-! Separating the prescribed moments from the purely local equation. -/
open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) heavy d
local notation "W" => cirMovingFactorCorrection hν hr (j : ℝ) heavy
local notation "T" => cirMovingAffineDrift hν hr (j : ℝ) heavy d

noncomputable def cirMovingLocalCurrent : V →L[ℝ] H :=
  (s.halfMap μ).comp X + (s.crossMap μ ξ).comp G + T

local notation "F" => cirMovingLocalCurrent hν hr j heavy s ξ d α
local notation "J" => cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ 0 α

noncomputable def cirMovingLocalForm : V →L[ℝ] V →L[ℝ] ℝ :=
  cirEnergyFluxForm F ((ξ^2/2) • G) (X+U) (Z+W)

local notation "E" => cirMovingLocalForm hν hr j heavy s ξ d α

theorem cirMovingLocalForm_apply (u v : V) :
    E u v = ⟪F u,X v + U v⟫_ℝ + ξ^2/2 * ⟪G u,Z v + W v⟫_ℝ := by
  change ⟪F u,X v + U v⟫_ℝ + ⟪(ξ^2/2) • G u,Z v + W v⟫_ℝ = _
  rw [real_inner_smul_left]

theorem cirMovingLocalForm_split (u v : V) :
    E u v = J u v + ⟪T u,X v⟫_ℝ + ⟪F u,U v⟫_ℝ + ξ^2/2 * ⟪G u,W v⟫_ℝ := by
  have hf : ⟪F u,X v⟫_ℝ =
      ⟪s.halfMap μ (X u),X v⟫_ℝ + ⟪s.crossMap μ ξ (G u),X v⟫_ℝ + ⟪T u,X v⟫_ℝ := by
    change ⟪s.halfMap μ (X u) + s.crossMap μ ξ (G u) + T u,X v⟫_ℝ = _
    rw [inner_add_left,inner_add_left]
  rw [cirMovingLocalForm_apply,cirMovingPrincipalForm_apply,zero_apply,sub_zero,
    inner_add_right,inner_add_right,hf]
  ring

section Light
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μ₀" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "X₀" => cirClosedEnergyGraph_component ν rate μ₀ 1
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "G₀" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "T₀" => cirMovingAffineDrift hν hr (j : ℝ) false d
local notation "R₀" => cirMovingStateRank hν hr (j : ℝ) false d α ha hb false
local notation "J₀" => cirMovingRankFlux hν hr (j : ℝ) false α ha hb

theorem cirMovingLocalCurrent_light (u : V₀) :
    cirMovingLocalCurrent hν hr j false s ξ d α u =
      cirMovingHorizontalCurrent hν hr j false s ξ d α ha hb u +
        cirMovingRankTransfer hν hr (j:ℝ) false s d α ha hb u := by
  change s.halfMap μ₀ (X₀ u) + s.crossMap μ₀ ξ (G₀ u) + T₀ u =
    s.halfMap μ₀ (X₀ u-J₀ (X₀ u)) + s.crossMap μ₀ ξ (G₀ u) + T₀ u - R₀ (S₀ u) +
    (s.halfMap μ₀ (J₀ (X₀ u))+R₀ (S₀ u))
  rw [map_sub]
  abel

theorem cirMovingLocalForm_light (u : V₀) :
    cirMovingLocalForm hν hr j false s ξ d α u =
      cirMovingCorrectedForm hν hr j false s ξ d α ha hb u +
        cirMovingRankLoad hν hr (j:ℝ) false s d α ha hb u := by
  ext1 v
  rw [add_apply,cirMovingLocalForm_apply,cirMovingCorrectedForm_apply,
    cirMovingRankLoad_apply,cirMovingLocalCurrent_light hν hr j s ξ d α ha hb u,inner_add_left]
  ring
end Light

end DufetelleMath.MathematicalFinance
