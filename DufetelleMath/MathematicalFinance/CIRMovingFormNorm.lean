/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCorrectedForm
import DufetelleMath.MathematicalFinance.CIREnergyFormPerturbation

/-! Operator bounds for the corrected spatial forms on both fixed graphs. -/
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
local notation "K" => cirMovingHorizontalBudget hν hr heavy B a₁ ξ
local notation "C" => cirHardyMultiplierBudget ν rate false
local notation "G₀" => cirMovingVerticalBudget ν rate

noncomputable def cirMovingFormBudget (B a₁ ξ : ℝ) :=
  cirMovingHorizontalBudget hν hr heavy B a₁ ξ * (1 + Real.sqrt (rate/ν)*B*C) +
    ξ^2/2 * G₀ * (G₀+C)

include ha hb in
theorem norm_cirMovingReverseVertical_le : ‖Z‖ ≤ G₀ := by
  have hm := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j : ℝ) heavy false
  refine (norm_sub_le Y ((-α/2) • M)).trans (add_le_add (norm_cirClosedEnergyGraph_component_op_le 2) ?_)
  rw [norm_smul,neg_div,norm_neg,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith : α/2 ≤ rate/8) hm (norm_nonneg _) (by positivity)

theorem norm_cirMovingCorrectedForm_le :
    ‖E‖ ≤ cirMovingFormBudget hν hr heavy B a₁ ξ := by
  have hm : ‖M‖ ≤ C := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j : ℝ) heavy false
  have hp := d.nonneg
  have hc := (norm_nonneg M).trans hm
  have hu : ‖U‖ ≤ Real.sqrt (rate/ν)*B*C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [mul_assoc (Real.sqrt (rate/ν)*B)]
    exact (norm_cirMovingPriceCorrection_le hν hr (j : ℝ) heavy d v).trans
      (mul_le_mul_of_nonneg_left ((M).le_of_opNorm_le hm v) (by positivity))
  have hw : ‖W‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hc fun v =>
    (norm_cirMovingFactorCorrection_le hν hr (j : ℝ) heavy v).trans ((M).le_of_opNorm_le hm v)
  have hx : ‖X+U‖ ≤ 1 + Real.sqrt (rate/ν)*B*C :=
    (norm_add_le X U).trans (add_le_add (norm_cirClosedEnergyGraph_component_op_le 1) hu)
  have hz : ‖Z+W‖ ≤ G₀ + C :=
    (norm_add_le Z W).trans (add_le_add (norm_cirMovingReverseVertical_le hν hr j heavy α ha hb) hw)
  have hf : ‖F‖ ≤ K := norm_cirMovingHorizontalCurrent_le hν hr j heavy s ξ d α ha hb
  let V₁ := (ξ^2/2) • G
  have hg : ‖V₁‖ ≤ ξ^2/2 * G₀ := by
    dsimp only [V₁]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_cirMovingVertical_le hν hr (j : ℝ) heavy ha hb) (by positivity)
  have he : E = cirEnergyFluxForm F 0 (X+U) 0 + cirEnergyFluxForm V₁ 0 (Z+W) 0 := by
    ext u v : 2
    change ⟪F u,(X+U) v⟫_ℝ + ⟪V₁ u,(Z+W) v⟫_ℝ =
      (⟪F u,(X+U) v⟫_ℝ + ⟪(0:H),0⟫_ℝ) + (⟪V₁ u,(Z+W) v⟫_ℝ + ⟪(0:H),0⟫_ℝ)
    rw [inner_zero_left,add_zero,add_zero]
  rw [he]
  refine (norm_add_le (cirEnergyFluxForm F 0 (X+U) 0) (cirEnergyFluxForm V₁ 0 (Z+W) 0)).trans (add_le_add ?_ ?_)
  · exact (norm_cirEnergyFluxForm_single_le F (X+U)).trans
      (mul_le_mul hf hx (norm_nonneg _) ((norm_nonneg _).trans hf))
  · exact (norm_cirEnergyFluxForm_single_le V₁ (Z+W)).trans
      (mul_le_mul hg hz (norm_nonneg _) ((norm_nonneg _).trans hg))

end DufetelleMath.MathematicalFinance
