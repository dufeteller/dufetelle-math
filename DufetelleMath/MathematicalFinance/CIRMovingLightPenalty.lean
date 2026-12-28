/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingObservationNorm
import DufetelleMath.MathematicalFinance.CIRMovingFormNorm
import Foundations.Analysis.SubmodulePenalty

/-! Penalize the moving original-gamma observation to get an evolution
on the entire fixed light graph. The additional form vanishes exactly
on centered inputs. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  (s : CIRMovingSurfaceAt a₀ a₁ r) (d : CIRMovingDriftAt B)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "Vg" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (Vg →L[ℝ] ℝ)
local notation "Wg" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) false false
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

noncomputable def cirMovingLightFormBudget (a₀ a₁ r B ξ : ℝ) :=
  cirMovingFormBudget hν hr false B a₁ ξ +
    cirMovingCommonSpeed hν hr a₀ a₁ r B ξ/2*(cirHardyMultiplierBudget ν rate false)^2

noncomputable def cirMovingLightPenalty (a₀ a₁ r B ξ : ℝ) :=
  kernelPenalty (cirMovingPrincipalCoercivity ν rate a₀ r ξ/2)
    (cirMovingCommonMass hν hr a₀ a₁ r B ξ)
    (cirMovingLightFormBudget hν hr a₀ a₁ r B ξ) ((2/3:ℝ)^ν)

local notation "K" => cirMovingLightFormBudget hν hr a₀ a₁ r B ξ
local notation "c₀" => cirMovingLightPenalty hν hr a₀ a₁ r B ξ

variable (ht : 0 ≤ t) (ht' : t ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "α" => R-L*t
local notation "htilt" => cirMovingCommonTilt_range hν hr s ht ht'
local notation "Z" => cirMovingCenteredObservation hν hr (j : ℝ) false α (htilt).1.le
local notation "F" => cirMovingCorrectedForm hν hr j false s ξ d α (htilt).1.le (htilt).2.2.2

noncomputable def cirMovingExtendedLightForm : Vg →L[ℝ] Y :=
  submodulePenaltyForm Wg (F + (L/2) • P) Z c₀

local notation "A" => cirMovingExtendedLightForm hν hr j s d ht ht'

theorem norm_cirMovingLightForm_le : ‖F + (L/2) • P‖ ≤ K := by
  have hl : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  exact norm_add_hilbertPivotMass_le F M
    (norm_cirMovingCorrectedForm_le hν hr j false s ξ d α (htilt).1.le (htilt).2.2.2)
    (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j:ℝ) false false) (half_pos hl).le

theorem cirMovingExtendedLightForm_centered {u : Vg} (hu : Z u = 0) :
    A u = (F + (L/2) • P) u :=
  submodulePenaltyForm_kernel Wg (F + (L/2) • P) Z c₀ hu

theorem norm_cirMovingExtendedLightForm_le (hξ : 0 < ξ) :
    ‖A‖ ≤ K + c₀*(cirMovingObservationBudget ν rate)^2 := by
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos s.positive s.gap hξ
  have hf := norm_cirMovingLightForm_le hν hr j s d ht ht'
  have hc : 0 ≤ c₀ := kernelPenalty_nonneg (half_pos hk)
    (show 0 ≤ β from le_max_left _ _) ((norm_nonneg (F + (L/2) • P)).trans hf)
  exact norm_submodulePenaltyForm_le Wg (F + (L/2) • P) Z hf
    (norm_cirMovingCenteredObservation_light_le hν hr (j:ℝ) (htilt).1.le (htilt).2.2.2) hc

theorem cirMovingExtendedLightForm_garding (hξ : 0 < ξ) (u : Vg) :
    (κ/2)/4*‖u‖^2 ≤ A u u + 2*β*‖S u‖^2 := by
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos s.positive s.gap hξ
  have hm : (2/3:ℝ)^ν ≤ (rate/(rate+α/2))^ν := by
    have ha := (htilt).1
    have hb := (htilt).2.2.2
    refine Real.rpow_le_rpow (by norm_num) ?_ (zero_lt_one.trans hν).le
    rw [le_div_iff₀ (by positivity)]
    linarith only [hb,hr]
  refine submodulePenaltyForm_garding Wg (F + (L/2) • P) Z S (half_pos hk)
    (show 0 ≤ β from le_max_left _ _) (by positivity) hm
    (norm_cirMovingLightForm_le hν hr j s d ht ht')
    (norm_cirClosedEnergyGraph_component_op_le 0)
    (cirMovingCenteredObservation_section hν hr (j:ℝ) false α (htilt).1.le) ?_ u
  exact fun v hv => cirMovingCorrectedForm_uniform hν hr j false s d hξ ht ht' v (fun _ => hv)

end DufetelleMath.MathematicalFinance
