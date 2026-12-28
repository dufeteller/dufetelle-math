/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms

/-! Uniform light-band bounds on the joint perturbation and its physical load. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "C[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "W" => cirHardyMultiplierBudget ν rate false
local notation "S" => cirClosedEnergyGraph_hardyMul hν hr j false false
local notation "M" => lpTopMultiplier μ 2
local notation "d" => Real.sqrt (rate/ν)

theorem norm_cirMixedVerticalFlux_le (c D : B) {ε : ℝ} (hc : ‖c‖ ≤ ε) (hD : ‖D‖ ≤ ε) :
    ‖cirMixedVerticalFlux hν hr j c D‖ ≤ (d⁻¹ + W)*ε := by
  have he := (norm_nonneg _).trans hc
  have h₁ : ‖(M c).comp C[1]‖ ≤ ε := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul ((lpTopMultiplier_apply_norm_le c).trans hc)
      (norm_cirClosedEnergyGraph_component_op_le 1) (norm_nonneg _) he).trans_eq (mul_one ε)
  have h₂ : ‖(M D).comp S‖ ≤ W*ε := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul ((lpTopMultiplier_apply_norm_le D).trans hD)
      (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j false false)
      (norm_nonneg _) he).trans_eq (mul_comm _ _)
  unfold cirMixedVerticalFlux
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ d⁻¹),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂

/-- Uniform in the price band for a given parameter triple. -/
noncomputable def cirJointPairBudget (ν rate : ℝ) :=
  max (cirLocalFluxCoefficientBudget ν rate)
    ((Real.sqrt (rate/ν))⁻¹ + cirHardyMultiplierBudget ν rate false)

theorem cirJointPairBudget_nonneg (ν rate : ℝ) : 0 ≤ cirJointPairBudget ν rate :=
  (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).trans (le_max_right _ _)

theorem norm_cirLocalDivergencePair_le (a b c D : B) {ε : ℝ}
    (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) (hc : ‖c‖ ≤ ε) (hD : ‖D‖ ≤ ε) (u : V) :
    ‖cirLocalDivergencePair hν hr j a b c D u‖ ≤ cirJointPairBudget ν rate*ε*‖u‖ := by
  have he := (norm_nonneg _).trans ha
  have h₀ : ‖(a,b,(0 : B))‖ ≤ ε := max_le ha (max_le hb ((show ‖(0 : B)‖ = 0 from norm_zero).le.trans he))
  let F := cirLocalHorizontalFluxCoefficientMap hν hr j false
  have hF : ‖F‖ ≤ cirJointPairBudget ν rate :=
    (norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr j false).trans (le_max_left _ _)
  have h₁ := (F.le_opNorm (a,b,0)).trans
    (mul_le_mul hF h₀ (norm_nonneg _) (cirJointPairBudget_nonneg ν rate))
  have h₂ := (norm_cirMixedVerticalFlux_le hν hr j c D hc hD).trans
    (mul_le_mul_of_nonneg_right (le_max_right (cirLocalFluxCoefficientBudget ν rate) _) he)
  exact max_le ((F (a,b,0)).le_of_opNorm_le h₁ u)
    ((cirMixedVerticalFlux hν hr j c D).le_of_opNorm_le h₂ u)

/-- Bound for the price score contribution to the light-band load. -/
noncomputable def cirLightLoadBudget (ν rate K : ℝ) :=
  1 + Real.sqrt (rate/ν)*cirHardyMultiplierBudget ν rate false*K + 1

theorem norm_cirPhysicalFluxPairSource_light (L : B) {K : ℝ} (hL : ‖L‖ ≤ K) :
    ‖cirPhysicalFluxPairSource hν hr j false L 0‖ ≤ cirLightLoadBudget ν rate K := by
  have h := norm_cirPhysicalFluxPairSource_le hν hr j false L 0
  have hx : ‖cirFluxTestScoreCoefficientMap hν hr j false false‖ ≤ d*W :=
    norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j false false
  rw [norm_zero,mul_zero,add_zero] at h
  exact h.trans (add_le_add (add_le_add (norm_cirClosedEnergyGraph_component_op_le 1)
    (mul_le_mul hx hL (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    (norm_cirClosedEnergyGraph_component_op_le 2))

end DufetelleMath.MathematicalFinance
