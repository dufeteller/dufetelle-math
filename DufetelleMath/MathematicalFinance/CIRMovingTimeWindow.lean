/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCorrectedEnergy

/-! A common speed and time window for both spatial forms, determined
only by coefficient bounds and factor parameters. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)

noncomputable def cirMovingCommonTail (a₀ a₁ r B ξ : ℝ) :=
  max 0 (max (cirMovingTailBudget hν hr false a₀ a₁ r B ξ)
    (cirMovingTailBudget hν hr true a₀ a₁ r B ξ))

noncomputable def cirMovingCommonMass (a₀ a₁ r B ξ : ℝ) :=
  max 0 (max (cirMovingMassBudget hν hr false a₀ a₁ r B ξ)
    (cirMovingMassBudget hν hr true a₀ a₁ r B ξ))

noncomputable def cirMovingCommonSpeed (a₀ a₁ r B ξ : ℝ) :=
  2*cirMovingCommonTail hν hr a₀ a₁ r B ξ+2

noncomputable def cirMovingCommonDuration (a₀ a₁ r B ξ : ℝ) :=
  cirMovingPrincipalRadius hν hr a₀ a₁ r / (2*cirMovingCommonSpeed hν hr a₀ a₁ r B ξ)

local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "C" => cirMovingCommonTail hν hr a₀ a₁ r B ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ

theorem cirMovingCommonSpeed_bounds :
    0 < L ∧ 2*C+1 < L ∧ C ≤ L/2 := by
  have hc : 0 ≤ C := le_max_left _ _
  change 0 < 2*C+2 ∧ 2*C+1 < 2*C+2 ∧ C ≤ (2*C+2)/2
  exact ⟨by linarith only [hc],by linarith,by linarith⟩

theorem cirMovingCommonDuration_pos (s : CIRMovingSurfaceAt a₀ a₁ r) :
    0 < T₀ := by
  have hp := cirMovingPrincipalRadius_range hν hr s.positive
    ((s.bounds 0).1.trans (s.bounds 0).2) s.gap
  have hl : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  exact div_pos hp.1 (by positivity)

theorem cirMovingCommonTilt_range (s : CIRMovingSurfaceAt a₀ a₁ r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T₀) :
    0 < R-L*t ∧ R/2 ≤ R-L*t ∧ R-L*t ≤ R ∧ R-L*t ≤ rate/4 := by
  have hp := cirMovingPrincipalRadius_range hν hr s.positive
    ((s.bounds 0).1.trans (s.bounds 0).2) s.gap
  have hl : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  have h := gammaMovingTilt_stays_in_range (rate := rate) hp.1.le hl ht ht'
  exact ⟨(half_pos hp.1).trans_le h.1,h.1,h.2.1,h.2.1.trans hp.2.le⟩

variable (j : ℤ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (d : CIRMovingDriftAt B) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) heavy

/-- Uniform spatial estimate at a date of any admissible initial
interval. The coefficients s and d may depend on the date and score
band. The radius, speed, duration and all constants are unchanged. -/
theorem cirMovingCorrectedForm_at_time (hξ : 0 < ξ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T₀)
    (u : V) (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy
      (R-L*t) (cirMovingCommonTilt_range hν hr s ht ht').1.le u = 0) :
    let h := cirMovingCommonTilt_range hν hr s ht ht'
    let A := cirMovingCorrectedForm hν hr j heavy s ξ d (R-L*t) h.1.le h.2.2.2
    κ/2*‖u‖^2 ≤ A u u + β*‖S u‖^2 + C*‖M u‖^2 := by
  intro h A
  have he := cirMovingCorrectedForm_garding hν hr j heavy s ξ d (R-L*t) h.1.le h.2.2.2
    hξ h.2.2.1 u hu
  have hm : cirMovingMassBudget hν hr heavy a₀ a₁ r B ξ ≤ β := by
    refine le_trans ?_ (le_max_right _ _)
    cases heavy
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hc : cirMovingTailBudget hν hr heavy a₀ a₁ r B ξ ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    cases heavy
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact he.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))

theorem cirMovingCorrectedForm_uniform (hξ : 0 < ξ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T₀)
    (u : V) (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy
      (R-L*t) (cirMovingCommonTilt_range hν hr s ht ht').1.le u = 0) :
    let h := cirMovingCommonTilt_range hν hr s ht ht'
    let A := cirMovingCorrectedForm hν hr j heavy s ξ d (R-L*t) h.1.le h.2.2.2
    κ/2*‖u‖^2 ≤ (A + (L/2) • P) u u + β*‖S u‖^2 := by
  intro h A
  have he := cirMovingCorrectedForm_at_time hν hr j heavy s d hξ ht ht' u hu
  have hl : C ≤ L/2 := (cirMovingCommonSpeed_bounds hν hr).2.2
  change κ/2*‖u‖^2 ≤ A u u + β*‖S u‖^2 + C*‖M u‖^2 at he
  rw [add_apply,smul_apply,add_apply,smul_apply,smul_eq_mul,cirMovingTailPotential_apply_self]
  linarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖M u‖)]

end DufetelleMath.MathematicalFinance
