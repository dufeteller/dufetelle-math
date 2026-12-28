/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingAffineDrift
import DufetelleMath.MathematicalFinance.CIRMovingTestCorrections

/-! Horizontal current of the conjugated moving equation. The heavy
equation retains only local terms here. Its known moment source is
supplied from the light state. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy α
local notation "T" => cirMovingAffineDrift hν hr (j : ℝ) heavy d
local notation "J" => cirMovingPrincipalRank hν hr j heavy α ha hb
local notation "U" => cirMovingRankSectionBound hν hr heavy false
local notation "K" => cirMovingStateRankBudget hν hr heavy B

/-- Only the first weight uses the feedback from the undifferentiated
state inside the operator. -/
noncomputable def cirMovingStateFeedback : H →L[ℝ] H :=
  if heavy then 0 else cirMovingStateRank hν hr (j : ℝ) heavy d α ha hb heavy

local notation "R" => cirMovingStateFeedback hν hr j heavy d α ha hb

theorem norm_cirMovingStateFeedback_le : ‖R‖ ≤ K := by
  have h := norm_cirMovingStateRank_le hν hr (j : ℝ) heavy d α ha hb heavy
  unfold cirMovingStateFeedback
  split
  · rw [norm_zero]
    exact (norm_nonneg _).trans h
  · exact h

theorem norm_cirMovingPrincipalRank_le : ‖J‖ ≤ U := by
  unfold cirMovingPrincipalRank
  split
  · rw [norm_zero]
    exact cirMovingRankSectionBound_nonneg hν hr heavy false
  · have h := cirMovingComp_norm_le (norm_cirMovingRankSections_le hν hr (j : ℝ) heavy α ha hb).2
      (norm_cirMovingRankObservation_le hν hr (j : ℝ) heavy α ha)
    rw [mul_one] at h
    exact h

noncomputable def cirMovingHorizontalBudget (B a₁ ξ : ℝ) :=
  a₁/2*(1+U)+Real.sqrt a₁ * |ξ| * cirMovingVerticalBudget ν rate +
    cirMovingAffineBudget ν rate B + cirMovingStateRankBudget hν hr heavy B

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

/-- Principal current, affine transport and original-gamma feedback in
the normalized horizontal pivot. -/
noncomputable def cirMovingHorizontalCurrent : V →L[ℝ] H :=
  (s.halfMap μ).comp (X-(J).comp X) + (s.crossMap μ ξ).comp G + T - (R).comp S

local notation "F" => cirMovingHorizontalCurrent hν hr j heavy s ξ d α ha hb

theorem norm_cirMovingHorizontalCurrent_le :
    ‖F‖ ≤ cirMovingHorizontalBudget hν hr heavy B a₁ ξ := by
  have hx : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hs : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  have hj := cirMovingComp_norm_le (norm_cirMovingPrincipalRank_le hν hr j heavy α ha hb) hx
  have hk := cirMovingComp_norm_le (norm_cirMovingStateFeedback_le hν hr j heavy d α ha hb) hs
  rw [mul_one] at hj hk
  have hu : ‖s.halfMap μ‖ ≤ a₁/2 := by
    exact norm_boundedRealLpMultiplier_le s.measurable_half
      (div_nonneg s.upper_pos.le (by norm_num)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact s.half_bound z.1)
  have h₁ := cirMovingComp_norm_le hu ((norm_sub_le _ _).trans (add_le_add hx hj))
  have h₂ := cirMovingComp_norm_le (s.norm_crossMap_le μ ξ)
    (norm_cirMovingVertical_le hν hr (j : ℝ) heavy ha hb)
  have h₃ := norm_cirMovingAffineDrift_le hν hr (j : ℝ) heavy d
  have h₄ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₄ h₃)) hk)

end DufetelleMath.MathematicalFinance
