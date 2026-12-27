/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AffineBochnerJetNorm
import Foundations.Analysis.BochnerOperatorFamilyJetNorm
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms

/-! Uniform jet budgets for the stationary physical flux load. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 175000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFluxJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFluxJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirFluxJetOperatorGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      ((Lp ℝ 2 μ × Lp ℝ 2 μ) →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option backward.isDefEq.respectTransparency true in
noncomputable local instance cirFluxJetScoreGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      ((Lp ℝ ⊤ μ × Lp ℝ ⊤ μ) →L[ℝ]
        (Lp ℝ 2 μ × Lp ℝ 2 μ) →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ
    (Lp ℝ ⊤ μ × Lp ℝ ⊤ μ) ((Lp ℝ 2 μ × Lp ℝ 2 μ) →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ)
    inferInstance (cirFluxJetOperatorGroup ν rate μ) inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "X" => (H × H)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "A" => (X →L[ℝ] Y)
local notation "κs" => (Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false

/-- The linear dependence of the physical load on its two logarithmic
scores has an operator-norm bound independent of price localization. -/
theorem norm_cirFluxPairScoreMap_uniform_le : ‖cirFluxPairScoreMap hν hr j heavy‖ ≤ κs := by
  let C := cirHardyMultiplierBudget ν rate false
  let U := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let W := cirFluxTestScoreCoefficientMap hν hr j heavy true
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hU : ‖U‖ ≤ Real.sqrt (rate/ν)*C := norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy false
  have hW : ‖W‖ ≤ C := by
    change ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖ ≤ cirHardyMultiplierBudget ν rate false
    simpa only [ite_true,one_mul] using norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy true
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hC)
  intro b
  change ‖cirPhysicalFluxPairSource hν hr j heavy b.1 b.2-cirPhysicalFluxPairSource hν hr j heavy 0 0‖ ≤ _
  have h := norm_cirPhysicalFluxPairSource_sub_le hν hr j heavy 0 b.1 0 b.2
  change _ ≤ ‖U‖*‖b.1-0‖+‖W‖*‖b.2-0‖ at h
  rw [sub_zero,sub_zero] at h
  refine h.trans ?_
  calc
    _ ≤ (Real.sqrt (rate/ν)*C)*‖b‖+C*‖b‖ := by
      exact add_le_add (mul_le_mul hU (le_max_left _ _) (norm_nonneg _) ((norm_nonneg U).trans hU))
        (mul_le_mul hW (le_max_right _ _) (norm_nonneg _) hC)
    _ = _ := by change _ = (Real.sqrt (rate/ν)+1)*C*‖b‖; ring

/-- The bounded form class of a flux load is affine in the scores.
Its finite derivative budget is uniform in the price center and weight. -/
theorem norm_iteratedDeriv_cirFluxSourceOperatorClass_uniform_le
    {b : ℝ → Lp (B × B) ⊤ τ} {d : ℝ} {n : ℕ} (hb : ContDiffAt ℝ n b d) :
    ‖iteratedDeriv n (fun t => cirFluxSourceOperatorClass hν hr j heavy (b t)) d‖ ≤
      2+κs*‖iteratedDeriv n b d‖ := by
  let C := cirPhysicalFluxPairSource hν hr j heavy 0 0
  let R := cirFluxPairScoreMap hν hr j heavy
  have hC : ‖C‖ ≤ 2 := by
    have h := norm_cirPhysicalFluxPairSource_le hν hr j heavy 0 0
    change ‖C‖ ≤ _ at h
    simp only [norm_zero,mul_zero,add_zero] at h
    exact h.trans ((add_le_add (norm_cirClosedEnergyGraph_component_op_le 1)
      (norm_cirClosedEnergyGraph_component_op_le 2)).trans_eq (by norm_num))
  have hR : ‖R‖ ≤ κs := norm_cirFluxPairScoreMap_uniform_le hν hr j heavy
  have he := @norm_iteratedDeriv_affineBochner_le ℝ (B × B) A _ τ _ _
    (cirFluxJetOperatorGroup ν rate μe) _ R C b n d hb
  exact he.trans (add_le_add hC (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))

/-- A common jet budget for scores and normalized source currents controls
the differentiated dual load by the same uniform physical constants. -/
theorem norm_iteratedDeriv_cirBochnerFluxLoadOfClass_uniform_le
    {b : ℝ → Lp (B × B) ⊤ τ} {f : ℝ → Lp X 2 τ} {d : ℝ} {n : ℕ}
    (hb : ContDiff ℝ n b) (hf : ContDiff ℝ n f) {K L : ℝ}
    (hK : ∀ i ≤ n, ‖iteratedDeriv i b d‖ ≤ K) (hL : ∀ i ≤ n, ‖iteratedDeriv i f d‖ ≤ L) :
    ‖iteratedDeriv n (fun t => lpTopOperatorFamily τ 2 (cirFluxSourceOperatorClass hν hr j heavy (b t)) (f t)) d‖ ≤
      (2 : ℝ)^n*(2+κs*K)*L := by
  let a (t : ℝ) := cirFluxSourceOperatorClass hν hr j heavy (b t)
  let C := cirPhysicalFluxPairSource hν hr j heavy 0 0
  let R := cirFluxPairScoreMap hν hr j heavy
  let lift := @ContinuousLinearMap.compLpL ℝ (B × B) A _ ⊤ τ _ (cirFluxJetOperatorGroup ν rate μe)
    ℝ ℝ _ _ _ _ (RingHom.id ℝ) _ _ R
  have hl : ContDiff ℝ n (fun t => lift (b t)) := by
    have hl := @ContinuousLinearMap.contDiff ℝ (Lp (B × B) ⊤ τ) (Lp A ⊤ τ) _ _ _ _ _ n lift
    exact hl.comp hb
  have ha : ContDiff ℝ n a := by
    change ContDiff ℝ n (fun t => boundedBochnerConstant τ C+lift (b t))
    exact contDiff_const.add hl
  have hκ : 0 ≤ κs := mul_nonneg (add_nonneg (Real.sqrt_nonneg _) zero_le_one) (Real.sqrt_nonneg _)
  exact @norm_iteratedDeriv_lpTopOperatorFamily_le_of_jet_budgets ℝ X Y _ τ _ _ _ _ 2 _ a f d n ha hf
    (2+κs*K) L (fun i hi => (norm_iteratedDeriv_cirFluxSourceOperatorClass_uniform_le hν hr j heavy
      (hb.of_le (by exact_mod_cast hi)).contDiffAt).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hK i hi) hκ))) hL

end DufetelleMath.MathematicalFinance
