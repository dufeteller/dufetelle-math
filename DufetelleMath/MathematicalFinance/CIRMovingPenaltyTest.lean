/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingConstantTest
import DufetelleMath.MathematicalFinance.CIRMovingObservationPair
import DufetelleMath.MathematicalFinance.CIRMovingLightPenalty

/-! The auxiliary light equation on moving constant tests has only
the time potential and a nonnegative scalar marginal damping term. -/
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
local notation "K" => cirMovingLightFormBudget hν hr a₀ a₁ r B ξ
local notation "c₀" => cirMovingLightPenalty hν hr a₀ a₁ r B ξ

variable (ht : 0 ≤ t) (ht' : t ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "α" => R-L*t
local notation "htilt" => cirMovingCommonTilt_range hν hr s ht ht'
local notation "Z" => cirMovingCenteredObservation hν hr (j : ℝ) false α (htilt).1.le
local notation "F" => cirMovingCorrectedForm hν hr j false s ξ d α (htilt).1.le (htilt).2.2.2
local notation "A" => cirMovingExtendedLightForm hν hr j s d ht ht'

local notation "D" => cirEnergyGraph_inverseTilt hν hr (j : ℝ) false α (htilt).1.le

noncomputable def cirMovingMarginalDamping (a₀ a₁ r B ξ t : ℝ) :=
  cirMovingLightPenalty hν hr a₀ a₁ r B ξ * (rate/(rate+
    (cirMovingPrincipalRadius hν hr a₀ a₁ r-cirMovingCommonSpeed hν hr a₀ a₁ r B ξ*t)))^ν

local notation "b" => cirMovingMarginalDamping hν hr a₀ a₁ r B ξ t

include s d ht ht' j in
theorem cirMovingMarginalDamping_nonneg (hξ : 0 < ξ) : 0 ≤ b := by
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos s.positive s.gap hξ
  have hf := norm_cirMovingLightForm_le hν hr j s d ht ht'
  have hc : 0 ≤ c₀ := kernelPenalty_nonneg (half_pos hk)
    (show 0 ≤ β from le_max_left _ _) ((norm_nonneg (F + (L/2) • P)).trans hf)
  have he : 0 < α := (htilt).1
  exact mul_nonneg hc (Real.rpow_nonneg (div_nonneg hr.le (add_pos hr he).le) ν)

private theorem scaled_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c m : ℝ) (u v : E) : c * inner ℝ u (m • v) = c*m * inner ℝ u v := by
  rw [real_inner_smul_right,mul_assoc]

theorem cirMovingExtendedLightForm_constantTest
    (hc : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u : Vg) (v : Wg) :
    A u (D v.val) = L/2 * P u (D v.val) + b * inner ℝ (Z u) v := by
  have h₁ : F u (D v.val) = 0 :=
    cirMovingCorrectedForm_light_constantTest_zero hν hr j s ξ d α
      (htilt).1.le (htilt).2.2.2 hc u v
  have h₂ : Z (D v.val) = ((rate/(rate+α))^ν) • v :=
    cirMovingCenteredObservation_inverseTilt_section hν hr (j : ℝ) false α (htilt).1.le v
  change F u (D v.val) + L/2 * P u (D v.val) + c₀ * inner ℝ (Z u) (Z (D v.val)) = _
  rw [h₁,zero_add,h₂]
  exact congrArg (fun x => L/2 * P u (D v.val) + x)
    (scaled_inner c₀ ((rate/(rate+α))^ν) (Z u) v)

end DufetelleMath.MathematicalFinance
