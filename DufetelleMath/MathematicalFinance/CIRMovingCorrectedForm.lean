/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHorizontalCurrent

/-! The conjugated spatial form for the fixed entrance density. This
includes the affine current, moment feedback and both score corrections.
The time derivative of the tilt is kept as a separate potential. -/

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
local notation "J" => cirMovingPrincipalRank hν hr j heavy α ha hb
local notation "R" => cirMovingStateFeedback hν hr j heavy d α ha hb
local notation "F" => cirMovingHorizontalCurrent hν hr j heavy s ξ d α ha hb
local notation "A" => cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ J α

noncomputable def cirMovingCorrectedForm : V →L[ℝ] V →L[ℝ] ℝ :=
  cirEnergyFluxForm F ((ξ^2/2) • G) (X+U) (Z+W)

local notation "E" => cirMovingCorrectedForm hν hr j heavy s ξ d α ha hb

theorem cirMovingCorrectedForm_apply (u v : V) :
    E u v = ⟪F u,X v + U v⟫_ℝ + ξ^2/2 * ⟪G u,Z v + W v⟫_ℝ := by
  change ⟪F u,X v + U v⟫_ℝ + ⟪(ξ^2/2) • G u,Z v + W v⟫_ℝ = _
  rw [real_inner_smul_left]

/-- Every term of the corrected form relative to the principal one.
The score corrections act on the total currents, including feedback. -/
theorem cirMovingCorrectedForm_split (u v : V) :
    E u v = A u v + ⟪T u,X v⟫_ℝ - ⟪R (S u),X v⟫_ℝ +
      ⟪F u,U v⟫_ℝ + ξ^2/2 * ⟪G u,W v⟫_ℝ := by
  have hf : ⟪F u,X v⟫_ℝ =
      ⟪s.halfMap μ (X u-J (X u)),X v⟫_ℝ + ⟪s.crossMap μ ξ (G u),X v⟫_ℝ +
      ⟪T u,X v⟫_ℝ - ⟪R (S u),X v⟫_ℝ := by
    change ⟪s.halfMap μ (X u-J (X u)) + s.crossMap μ ξ (G u) +
      T u - R (S u),X v⟫_ℝ = _
    rw [inner_sub_left,inner_add_left,inner_add_left]
  rw [cirMovingCorrectedForm_apply,cirMovingPrincipalForm_apply,
    inner_add_right,inner_add_right,hf]
  ring

end DufetelleMath.MathematicalFinance
