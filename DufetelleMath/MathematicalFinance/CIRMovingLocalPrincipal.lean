/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLocalForm

/-! The local operator has no rank correction and its comparison is
valid on the entire light graph, without centering. -/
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

open private combine_principal_budgets from
  DufetelleMath.MathematicalFinance.CIRMovingPrincipalEnergy
open DufetelleMath.MeasureTheory

local notation "p" => cirMovingPriceMargin ν rate a₀ r
local notation "β" => cirMovingPrincipalMass ν rate a₀ a₁ r ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "C" => cirMovingShiftTailCost rate a₁ ξ (p/4)
local notation "F" => cirMovingLocalCurrent hν hr j heavy s ξ d α
local notation "J" => cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ 0 α

include ha hb in
theorem cirMovingLocalPrincipal_garding (u : V) :
    κ*‖u‖^2 ≤ J u u + (β+κ)*‖S u‖^2 + C*‖M u‖^2 := by
  have hp : 0 < p := cirMovingPriceMargin_pos s.positive s.gap
  have hm : 0 ≤ β := by unfold cirMovingPrincipalMass; positivity
  have hx := mul_le_mul_of_nonneg_right
    ((half_le_self hp.le).trans (cirMovingPriceMargin_le (ν := ν) (rate := rate) s)) (sq_nonneg ‖X u‖)
  have he : p/2*‖X u‖^2 + (1-r)/2*ξ^2*‖Y u‖^2 - β*‖S u‖^2 ≤
      cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ 0 0 u u := by
    refine le_trans ?_ (cirMovingPrincipalForm_local_lower hν hr s ξ (j : ℝ) heavy u)
    linarith only [hx,mul_nonneg hm (sq_nonneg ‖S u‖)]
  have ht := cirMovingPrincipalForm_tail hν hr (j : ℝ) heavy s ξ 0 ha hb
    (show 0 < p/4 by positivity) u
  exact combine_principal_budgets (cirClosedEnergyGraph_norm_sq_eq_components u) he ht

include ha hb in
theorem norm_cirMovingLocalCurrent_le :
    ‖F‖ ≤ cirMovingHorizontalBudget hν hr heavy B a₁ ξ := by
  have hx : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hu : ‖s.halfMap μ‖ ≤ a₁/2 :=
    norm_boundedRealLpMultiplier_le s.measurable_half
      (div_nonneg s.upper_pos.le (by norm_num)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact s.half_bound z.1)
  have hp : 0 ≤ cirMovingStateRankBudget hν hr heavy B := (norm_nonneg _).trans
    (norm_cirMovingStateRank_le hν hr (j:ℝ) heavy d α ha hb heavy)
  have h₁ := cirMovingComp_norm_le hu
    (hx.trans (le_add_of_nonneg_right (cirMovingRankSectionBound_nonneg hν hr heavy false)))
  have h₂ := cirMovingComp_norm_le (s.norm_crossMap_le μ ξ)
    (norm_cirMovingVertical_le hν hr (j : ℝ) heavy ha hb)
  have h₃ := norm_cirMovingAffineDrift_le hν hr (j : ℝ) heavy d
  have h₄ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  exact ((norm_add_le _ _).trans (add_le_add h₄ h₃)).trans (le_add_of_nonneg_right hp)

end DufetelleMath.MathematicalFinance
