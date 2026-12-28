/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCorrectedForm

/-! Estimates for the score and moment terms in the actual shifted
spatial form. The constants are independent of time and price band. -/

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

local notation "E" => cirMovingCorrectedForm hν hr j heavy s ξ d α ha hb
local notation "K" => cirMovingStateRankBudget hν hr heavy B
local notation "U₀" => cirMovingHorizontalBudget hν hr heavy B a₁ ξ
local notation "G₀" => cirMovingVerticalBudget ν rate

noncomputable def cirMovingScoreBudget (B a₁ ξ : ℝ) :=
  cirMovingHorizontalBudget hν hr heavy B a₁ ξ * (Real.sqrt (rate/ν)*B) +
    ξ^2/2 * cirMovingVerticalBudget ν rate

local notation "C" => cirMovingScoreBudget hν hr heavy B a₁ ξ

theorem cirMovingFeedback_pair_bound (u : V) :
    |⟪R (S u), X u⟫_ℝ| ≤ K * ‖u‖ * ‖S u‖ := by
  have hrank := (R).le_of_opNorm_le (norm_cirMovingStateFeedback_le hν hr j heavy d α ha hb) (S u)
  have hx := (X).le_of_opNorm_le (norm_cirClosedEnergyGraph_component_op_le 1) u
  rw [one_mul] at hx
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hrank hx (norm_nonneg _) ((norm_nonneg _).trans hrank)).trans_eq (by ring))

theorem cirMovingPriceScore_pair_bound (u : V) :
    |⟪F u,U u⟫_ℝ| ≤ U₀ * (Real.sqrt (rate/ν)*B) * ‖u‖ * ‖M u‖ := by
  have hf := (F).le_of_opNorm_le (norm_cirMovingHorizontalCurrent_le hν hr j heavy s ξ d α ha hb) u
  have hu := norm_cirMovingPriceCorrection_le hν hr (j : ℝ) heavy d u
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hf hu (norm_nonneg _) ((norm_nonneg _).trans hf)).trans_eq (by ring))

include ha hb in
theorem cirMovingFactorScore_pair_bound (u : V) :
    |ξ^2/2 * ⟪G u,W u⟫_ℝ| ≤ ξ^2/2 * G₀ * ‖u‖ * ‖M u‖ := by
  have hg := (G).le_of_opNorm_le (norm_cirMovingVertical_le hν hr (j : ℝ) heavy ha hb) u
  have hw := norm_cirMovingFactorCorrection_le hν hr (j : ℝ) heavy u
  have hp := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hg hw (norm_nonneg _) ((norm_nonneg _).trans hg))
  rw [abs_mul,abs_of_nonneg (show 0 ≤ ξ^2/2 by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)

/-- Beyond the principal form, only the affine mass and tail terms and
two products of one graph norm with a mass or tail norm remain. -/
theorem cirMovingCorrectedForm_error (u : V) :
    A u u ≤ E u u + ((B*ν)/2*‖S u‖^2 + (B*rate/ν+B*rate)/2*‖M u‖^2) +
      K*‖u‖*‖S u‖ + C*‖u‖*‖M u‖ := by
  have ht := cirMovingAffineDrift_diagonal hν hr (j : ℝ) heavy d u
  have hk := cirMovingFeedback_pair_bound hν hr j heavy d α ha hb u
  have hu := cirMovingPriceScore_pair_bound hν hr j heavy s ξ d α ha hb u
  have hw := cirMovingFactorScore_pair_bound hν hr j heavy ξ α ha hb u
  rw [cirMovingCorrectedForm_split]
  unfold cirMovingScoreBudget
  linarith only [(abs_le.mp ht).1,(abs_le.mp hk).2,(abs_le.mp hu).1,(abs_le.mp hw).1]

end DufetelleMath.MathematicalFinance
