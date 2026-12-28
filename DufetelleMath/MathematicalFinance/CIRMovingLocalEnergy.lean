/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLocalPrincipal

/-! The same time window controls the local light equation on the
entire graph. This allows comparison before one knows centering. -/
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

open private combine_moving_errors from
  DufetelleMath.MathematicalFinance.CIRMovingCorrectedEnergy

local notation "F" => cirMovingLocalCurrent hν hr j heavy s ξ d α
local notation "J" => cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ 0 α
local notation "E" => cirMovingLocalForm hν hr j heavy s ξ d α
local notation "K" => cirMovingStateRankBudget hν hr heavy B
local notation "U₀" => cirMovingHorizontalBudget hν hr heavy B a₁ ξ
local notation "C" => cirMovingScoreBudget hν hr heavy B a₁ ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

include ha hb in
theorem cirMovingLocalForm_error (u : V) :
    J u u ≤ E u u + ((B*ν)/2*‖S u‖^2 + (B*rate/ν+B*rate)/2*‖M u‖^2) +
      K*‖u‖*‖S u‖ + C*‖u‖*‖M u‖ := by
  have ht := cirMovingAffineDrift_diagonal hν hr (j : ℝ) heavy d u
  have hk : 0 ≤ K := (norm_nonneg _).trans
    (norm_cirMovingStateRank_le hν hr (j:ℝ) heavy d α ha hb heavy)
  have hu : |⟪F u,U u⟫_ℝ| ≤ U₀ * (Real.sqrt (rate/ν)*B) * ‖u‖ * ‖M u‖ := by
    have hf := (F).le_of_opNorm_le (norm_cirMovingLocalCurrent_le hν hr j heavy s ξ d α ha hb) u
    have hv := norm_cirMovingPriceCorrection_le hν hr (j : ℝ) heavy d u
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hf hv (norm_nonneg _) ((norm_nonneg _).trans hf)).trans_eq (by ring))
  have hw := cirMovingFactorScore_pair_bound hν hr j heavy ξ α ha hb u
  rw [cirMovingLocalForm_split]
  unfold cirMovingScoreBudget
  have hp : 0 ≤ K*‖u‖*‖S u‖ := by positivity
  linarith only [(abs_le.mp ht).1,hp,(abs_le.mp hu).1,(abs_le.mp hw).1]

local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) heavy
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ

include ha hb in
theorem cirMovingLocalForm_garding (hξ : 0 < ξ) (u : V) :
    κ/2*‖u‖^2 ≤ E u u + cirMovingMassBudget hν hr heavy a₀ a₁ r B ξ * ‖S u‖^2 +
      cirMovingTailBudget hν hr heavy a₀ a₁ r B ξ * ‖M u‖^2 :=
  combine_moving_errors (cirMovingPrincipalCoercivity_pos s.positive s.gap hξ)
    (cirMovingLocalPrincipal_garding hν hr j heavy s ξ α ha hb u)
    (cirMovingLocalForm_error hν hr j heavy s ξ d α ha hb u)

include ha hb in
theorem cirMovingLocalForm_uniform (hξ : 0 < ξ) (u : V) :
    κ/2*‖u‖^2 ≤ (E + (L/2) • P) u u + β*‖S u‖^2 := by
  have h := cirMovingLocalForm_garding hν hr j heavy s ξ d α ha hb hξ u
  have hm : cirMovingMassBudget hν hr heavy a₀ a₁ r B ξ ≤ β := by
    refine le_trans ?_ (le_max_right _ _)
    cases heavy
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hc : cirMovingTailBudget hν hr heavy a₀ a₁ r B ξ ≤ L/2 := by
    refine le_trans ?_ (cirMovingCommonSpeed_bounds hν hr).2.2
    refine le_trans ?_ (le_max_right _ _)
    cases heavy
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [add_apply,smul_apply,add_apply,smul_apply,smul_eq_mul,cirMovingTailPotential_apply_self]
  linarith only [h,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖S u‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖M u‖)]

end DufetelleMath.MathematicalFinance
