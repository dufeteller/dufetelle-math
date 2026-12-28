/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHeavyPath
import DufetelleMath.MathematicalFinance.CIRMovingFormNorm
import DufetelleMath.MathematicalFinance.CIRMovingTailInverse

/-! Local heavy equation for the moving surface. At this stage the
rank current calculated at the light level belongs to the source. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) true
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) true
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

noncomputable local instance cirMovingHeavyFormGroup : NormedAddCommGroup (V →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B)

noncomputable def cirMovingHeavySpatial (hT' : T ≤ T₀) (t : Icc (0 : ℝ) T) : V →L[ℝ] Y :=
  let h := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingCorrectedForm hν hr j true (s t) ξ (d t) (R-L*(t : ℝ)) h.1.le h.2.2.2

noncomputable def cirMovingHeavyFormBudget (a₀ a₁ r B ξ : ℝ) :=
  cirMovingFormBudget hν hr true B a₁ ξ +
    cirMovingCommonSpeed hν hr a₀ a₁ r B ξ/2*(cirHardyMultiplierBudget ν rate false)^2

variable (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
noncomputable def cirMovingHeavyForm (t : Icc (0:ℝ) T) : V →L[ℝ] Y :=
  cirMovingHeavySpatial hν hr j s d hT' t + (L/2) • P

local notation "A" => cirMovingHeavyForm hν hr j s d hT'
local notation "K" => cirMovingHeavyFormBudget hν hr a₀ a₁ r B ξ

private theorem norm_scaled_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E →L[ℝ] E →L[ℝ] ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : ‖W‖ ≤ b) :
    ‖a • W‖ ≤ a*b := by
  have h₀ : 0 ≤ a*b := mul_nonneg ha ((norm_nonneg W).trans hb)
  refine ContinuousLinearMap.opNorm_le_bound _ h₀ fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h₀ (norm_nonneg x)) fun y => ?_
  change ‖a * W x y‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg ha,mul_assoc (a*b),mul_assoc]
  have h := (W x).le_opNorm y
  have h' := mul_le_mul_of_nonneg_right (W.le_of_opNorm_le hb x) (norm_nonneg y)
  rw [mul_assoc] at h'
  exact mul_le_mul_of_nonneg_left (h.trans h') ha

theorem norm_cirMovingHeavyForm_le (t : Icc (0:ℝ) T) : ‖A t‖ ≤ K := by
  let h := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hf := norm_cirMovingCorrectedForm_le hν hr j true (s t) ξ (d t) (R-L*(t:ℝ))
    h.1.le h.2.2.2
  have hl : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  refine (norm_add_le (cirMovingHeavySpatial hν hr j s d hT' t) ((L/2) • P)).trans
    (add_le_add hf ?_)
  exact norm_scaled_form P (half_pos hl).le (norm_cirMovingTailPotential_le hν hr (j:ℝ) true)

theorem cirMovingHeavyForm_diagonal (hξ : 0 < ξ) (t : Icc (0:ℝ) T) (u : V) :
    κ/2*‖u‖^2 ≤ A t u u + (2*β)/2*‖S u‖^2 := by
  rw [mul_div_cancel_left₀ β (by norm_num : (2:ℝ) ≠ 0)]
  exact cirMovingCorrectedForm_uniform hν hr j true (s t) (d t) hξ t.2.1
    (t.2.2.trans hT') u (fun h => False.elim ((by decide : true ≠ false) h))

theorem continuous_cirMovingHeavyForm_apply (hT : 0 ≤ T) (h : HasCIRMovingPricePath s d)
    (u : V) : Continuous (fun t => A t u) := by
  let α (t : Icc (0:ℝ) T) := R-L*(t:ℝ)
  have hc : Continuous α :=
    continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have hrange (t : Icc (0:ℝ) T) := cirMovingCommonTilt_range hν hr (s t) t.2.1
    (t.2.2.trans hT')
  have hf := continuous_cirMovingCorrectedForm_heavy hν hr j ξ α
    (fun t => (hrange t).1.le) (fun t => (hrange t).2.2.2) h ⟨0,le_rfl,hT⟩ hc u
  exact hf.add (continuous_const (y := (L/2) • (P u)))

end DufetelleMath.MathematicalFinance
