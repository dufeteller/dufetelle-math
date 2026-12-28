/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingDriftAt
import DufetelleMath.MathematicalFinance.CIRMovingPrincipalEnergy

/-! The two logarithmic score corrections multiply the same tail
coordinate. The exponential test correction is already included in the
opposite vertical shift. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] (d : CIRMovingDriftAt B)
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "W" => cirMovingPriceMap μ d.measurable_score d.bound_score

noncomputable def cirMovingPriceCorrection : V →L[ℝ] H := Real.sqrt (rate/ν) • (W).comp M

local notation "U" => cirMovingPriceCorrection hν hr j heavy d

theorem cirMovingPriceCorrection_ae (v : V) :
    U v =ᵐ[μ] fun z => d.score z.1 * Real.sqrt (rate*z.2/ν) * S v z := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (rate/ν)) (W (M v)),
    cirMovingPriceMap_ae μ d.measurable_score d.bound_score (M v),
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false v] with z hs hw hm
  change (Real.sqrt (rate/ν) • W (M v) : H) z = _
  change M v z = Real.sqrt z.2 * S v z at hm
  have hp := zero_lt_one.trans hν
  rw [hs,Pi.smul_apply,smul_eq_mul,hw,hm,
    show rate*z.2/ν = rate/ν*z.2 by ring,Real.sqrt_mul (by positivity)]
  ring

theorem norm_cirMovingPriceCorrection_le (v : V) :
    ‖U v‖ ≤ Real.sqrt (rate/ν)*B*‖M v‖ := by
  change ‖Real.sqrt (rate/ν) • W (M v)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((W).le_of_opNorm_le
    (norm_cirMovingPriceMap_le μ d.measurable_score d.bound_score) (M v)) (Real.sqrt_nonneg _)

local notation "b" => (fun z : ℝ × ℝ => if heavy then (1+z.2)⁻¹ else 0)

private theorem measurable_factorScore : AEStronglyMeasurable b μ := by
  cases heavy <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

omit [IsLocallyFiniteMeasure μ] in
include hν in
private theorem bound_factorScore : ∀ᵐ z ∂μ, ‖b z‖ ≤ 1 := by
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hz
  cases heavy
  · simp
  · change ‖(1+z.2)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)

local notation "R" => boundedRealLpMultiplier (p := 2)
  (measurable_factorScore (ν := ν) (rate := rate) j heavy)
  (bound_factorScore (rate := rate) hν j heavy)

noncomputable def cirMovingFactorCorrection : V →L[ℝ] H := (R).comp M

local notation "Z" => cirMovingFactorCorrection hν hr j heavy

theorem cirMovingFactorCorrection_ae (v : V) :
    Z v =ᵐ[μ] fun z => b z * (Real.sqrt z.2 * S v z) := by
  refine (boundedRealLpMultiplier_ae (measurable_factorScore j heavy)
    (bound_factorScore hν j heavy) (M v)).trans ?_
  exact (cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false v).mono
    fun z hz => congrArg (b z * ·) hz

theorem norm_cirMovingFactorCorrection_le (v : V) : ‖Z v‖ ≤ ‖M v‖ := by
  have hn := (R).le_of_opNorm_le
    (norm_boundedRealLpMultiplier_le (measurable_factorScore j heavy) zero_le_one
      (bound_factorScore hν j heavy)) (M v)
  rw [one_mul] at hn
  exact hn

noncomputable def cirMovingVerticalBudget (ν rate : ℝ) :=
  1+rate/8 * cirHardyMultiplierBudget ν rate false

theorem norm_cirMovingVertical_le {α : ℝ} (hα : 0 ≤ α) (ha : α ≤ rate/4) :
    ‖cirMovingClosedVerticalGradient hν hr j heavy α‖ ≤ cirMovingVerticalBudget ν rate := by
  have hm := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false
  refine (norm_sub_le Y ((α/2) • M)).trans (add_le_add (norm_cirClosedEnergyGraph_component_op_le 2) ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith : α/2 ≤ rate/8) hm (norm_nonneg _) (by positivity)

end DufetelleMath.MathematicalFinance
