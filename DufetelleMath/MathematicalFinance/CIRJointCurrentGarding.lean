/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointPairBudget
import DufetelleMath.MathematicalFinance.CIRJointCurrentLocality
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalGarding

/-! A common energy margin for the two joint coefficient corrections. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "J" => cirJointCurrentForm hν hr j

noncomputable def cirJointCurrentBudget (ν rate K : ℝ) :=
  cirLightLoadBudget ν rate K * cirJointPairBudget ν rate

theorem cirJointCurrentBudget_nonneg (ν rate : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ cirJointCurrentBudget ν rate K := by
  refine mul_nonneg ?_ (cirJointPairBudget_nonneg ν rate)
  unfold cirLightLoadBudget cirHardyMultiplierBudget
  positivity

theorem norm_cirJointCurrentForm_le (a b c D L : B) {ε K : ℝ}
    (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) (hc : ‖c‖ ≤ ε) (hD : ‖D‖ ≤ ε) (hL : ‖L‖ ≤ K) :
    ‖J a b c D L‖ ≤ cirJointCurrentBudget ν rate K * ε := by
  have he := (norm_nonneg _).trans ha
  have hk := (norm_nonneg _).trans hL
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (cirJointCurrentBudget_nonneg ν rate hk) he) fun u => ?_
  rw [cirJointCurrentForm_apply]
  have h := norm_cirPhysicalFluxPairSource_light hν hr j L hL
  have h₁ := norm_cirLocalDivergencePair_le hν hr j a b c D ha hb hc hD u
  refine ((cirPhysicalFluxPairSource hν hr j false L 0).le_of_opNorm_le h _).trans ?_
  unfold cirJointCurrentBudget
  rw [mul_assoc _ _ ε,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ ((norm_nonneg (cirPhysicalFluxPairSource hν hr j false L 0)).trans h)

theorem exists_cirJointCurrentTolerance (ν rate : ℝ) {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ cirJointCurrentBudget ν rate K*ε + cirJointCurrentBudget ν rate K*ε ≤ κ/2 := by
  let C := cirJointCurrentBudget ν rate K
  have hc : 0 ≤ C := cirJointCurrentBudget_nonneg ν rate hK
  let ε := κ/(4*(C+1))
  have he : 0 < ε := by unfold ε; positivity
  have h : 4*(C+1)*ε = κ := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,he,?_⟩
  change C*ε+C*ε ≤ κ/2
  linarith only [h,he]

private theorem twoFormMargin {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (P : X →L[ℝ] H) (A F G : X →L[ℝ] X →L[ℝ] ℝ)
    {κ β r : ℝ} (hA : ∀ u, κ*‖u‖^2 ≤ A u u+β*‖P u‖^2)
    (hF : ‖F‖ ≤ r) (hG : ‖G‖ ≤ r) (hr : r+r ≤ κ/2) (u : X) :
    κ/2*‖u‖^2 ≤ (A + (F + G)) u u + β*‖P u‖^2 := by
  have he : ‖(A + (F + G))-A‖ ≤ κ/2 := by
    have eq : A + (F + G) - A = F + G := by
      ext x y : 2
      simp only [add_apply,sub_apply]
      ring
    exact (congrArg norm eq).le.trans ((norm_add_le F G).trans ((add_le_add hF hG).trans hr))
  have h := garding_of_spatialForm_perturbation P A (A + (F + G)) hA he u
  rwa [show κ-κ/2 = κ/2 by ring] at h

/-- Retain half of the frozen Gårding margin for the two horizontal
and covariance increments together. -/
theorem cirJointCurrentForm_garding (A : V →L[ℝ] V →L[ℝ] ℝ)
    (a b c D a' b' c' D' L : B) {κ β K ε : ℝ}
    (hA : ∀ u, κ*‖u‖^2 ≤ A u u+β*‖S u‖^2)
    (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) (hc : ‖c‖ ≤ ε) (hD : ‖D‖ ≤ ε)
    (ha' : ‖a'‖ ≤ ε) (hb' : ‖b'‖ ≤ ε) (hc' : ‖c'‖ ≤ ε) (hD' : ‖D'‖ ≤ ε)
    (hL : ‖L‖ ≤ K)
    (hε : cirJointCurrentBudget ν rate K*ε + cirJointCurrentBudget ν rate K*ε ≤ κ/2) (u : V) :
    κ/2*‖u‖^2 ≤ (A + (J a b c D L + J a' b' c' D' L)) u u + β*‖S u‖^2 := by
  let F := J a b c D L
  let G := J a' b' c' D' L
  have h₁ := norm_cirJointCurrentForm_le hν hr j a b c D L ha hb hc hD hL
  have h₂ := norm_cirJointCurrentForm_le hν hr j a' b' c' D' L ha' hb' hc' hD' hL
  exact twoFormMargin S A F G hA h₁ h₂ hε u

end DufetelleMath.MathematicalFinance
