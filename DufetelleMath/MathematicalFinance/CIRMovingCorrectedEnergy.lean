/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCorrectionBounds

/-! Full spatial Gårding estimate for the conjugated centered light
equation and the local heavy equation with frozen price density. -/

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

private theorem absorb_moving_pair {k : ℝ} (hk : 0 < k) (x y b : ℝ) :
    b*x*y ≤ k/4*x^2+b^2/k*y^2 := by
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add,←mul_assoc k (b^2/k),mul_div_cancel₀ _ hk.ne']
  nlinarith only [sq_nonneg (k*x-2*b*y)]

private theorem combine_moving_errors {k g x y m c p q f e u₀ v₀ : ℝ} (hk : 0 < k)
    (hp : k*g^2 ≤ f + m*x^2 + c*y^2)
    (he : f ≤ e + (p*x^2 + q*y^2) + u₀*g*x + v₀*g*y) :
    k/2*g^2 ≤ e + (m+p+u₀^2/k)*x^2 + (c+q+v₀^2/k)*y^2 := by
  linarith only [hp,he,absorb_moving_pair hk g x u₀,absorb_moving_pair hk g y v₀]

noncomputable def cirMovingMassBudget (a₀ a₁ r B ξ : ℝ) :=
  let k := cirMovingPrincipalCoercivity ν rate a₀ r ξ
  (cirMovingPrincipalMass ν rate a₀ a₁ r ξ + k) + (B*ν)/2 +
    (cirMovingStateRankBudget hν hr heavy B)^2/k

noncomputable def cirMovingTailBudget (a₀ a₁ r B ξ : ℝ) :=
  let k := cirMovingPrincipalCoercivity ν rate a₀ r ξ
  cirMovingShiftTailCost rate a₁ ξ (cirMovingPriceMargin ν rate a₀ r/4) +
    (B*rate/ν+B*rate)/2 + (cirMovingScoreBudget hν hr heavy B a₁ ξ)^2/k

local notation "E" => cirMovingCorrectedForm hν hr j heavy s ξ d α ha hb
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingMassBudget hν hr heavy a₀ a₁ r B ξ
local notation "C" => cirMovingTailBudget hν hr heavy a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) heavy

/-- All the local affine, score and moment errors have been paid. Only
a mass cost and a tail cost remain. Neither coefficient involves the
speed, the price center or a price derivative order. -/
theorem cirMovingCorrectedForm_garding (hξ : 0 < ξ)
    (hstrip : α ≤ cirMovingPrincipalRadius hν hr a₀ a₁ r)
    (u : V) (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy α ha u = 0) :
    κ/2*‖u‖^2 ≤ E u u + β*‖S u‖^2 + C*‖M u‖^2 := by
  have hp := cirMovingPrincipalForm_garding hν hr j heavy s ξ α ha hstrip u hu
  have he := cirMovingCorrectedForm_error hν hr j heavy s ξ d α ha hb u
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos s.positive s.gap hξ
  exact combine_moving_errors hk hp he

theorem cirMovingCorrectedForm_compensated (hξ : 0 < ξ)
    (hstrip : α ≤ cirMovingPrincipalRadius hν hr a₀ a₁ r) {L : ℝ} (hL : C ≤ L/2)
    (u : V) (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy α ha u = 0) :
    κ/2*‖u‖^2 ≤ (E + (L/2) • P) u u + β*‖S u‖^2 := by
  have h := cirMovingCorrectedForm_garding hν hr j heavy s ξ d α ha hb hξ hstrip u hu
  rw [add_apply,smul_apply,add_apply,smul_apply,smul_eq_mul,cirMovingTailPotential_apply_self]
  linarith only [h,mul_le_mul_of_nonneg_right hL (sq_nonneg ‖M u‖)]

end DufetelleMath.MathematicalFinance
