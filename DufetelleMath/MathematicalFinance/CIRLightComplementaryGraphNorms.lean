/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm
import DufetelleMath.MathematicalFinance.CIRLightComplementaryGraphs
import Foundations.Analysis.ComplementarySectionNorms

/-! Simultaneous decomposition of the light time graph and the dual source space. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightSplitNormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightSplitNormSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "p₀" => cirConstantMarginalProjection hν hr j false
local notation "p₁" => cirClosedConstantCenter hν hr j false
local notation "i₀" => (K₀).subtypeL
local notation "i₁" => (K₁).subtypeL
local notation "r₀" => cirLightMarginalSourceRestriction hν hr j
local notation "l₀" => cirLightMarginalSourceLift hν hr j
local notation "r₁" => cirCenteredFluxSourceRestriction hν hr j false
local notation "l₁" => cirLightCenteredSourceLift hν hr j
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)

noncomputable local instance cirLightSplitNormScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightSplitNormScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

private theorem norm_dual_precompose_le {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : X →L[ℝ] Z) : ‖(ContinuousLinearMap.compL ℝ X Z ℝ).flip Q‖ ≤ ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  exact (z.opNorm_comp_le Q).trans_eq (mul_comm _ _)

/-- The full Bochner source splits into two restrictions of norm at most one. -/
theorem norm_cirLightSourceScalarCenteredEquiv_le :
    ‖(cirLightSourceScalarCenteredEquiv (T := T) hν hr j).toContinuousLinearMap‖ ≤ 1 := by
  let E := cirLightSourceScalarCenteredEquiv (T := T) hν hr j
  have h₀ : ‖i₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (one_mul _).symm.le
  have h₁ : ‖i₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (one_mul _).symm.le
  have hr₀ : ‖r₀‖ ≤ 1 := (norm_dual_precompose_le i₀).trans h₀
  have hr₁ : ‖r₁‖ ≤ 1 := (norm_dual_precompose_le i₁).trans h₁
  refine ContinuousLinearMap.opNorm_le_bound E.toContinuousLinearMap zero_le_one fun x => ?_
  change max ‖(r₀).compLpL 2 τ x‖ ‖(r₁).compLpL 2 τ x‖ ≤ 1*‖x‖
  exact max_le (((r₀).compLpL 2 τ).le_of_opNorm_le ((r₀).norm_compLpL_le.trans hr₀) x)
    (((r₁).compLpL 2 τ).le_of_opNorm_le ((r₁).norm_compLpL_le.trans hr₁) x)

/-- Adding both components of the time graph has a bound depending only on the gamma shape. -/
theorem norm_cirLightTimeGraphScalarCenteredEquiv_symm_le :
    ‖(cirLightTimeGraphScalarCenteredEquiv (T := T) hν hr j).symm.toContinuousLinearMap‖ ≤
      2+2*Real.sqrt (1+ν/(ν-1)) := by
  let E := cirLightTimeGraphScalarCenteredEquiv (T := T) hν hr j
  let L₀ := zeroTraceTimeGraphMap (μ := τ) J₀ J 0 i₀ l₀ (cirLightMarginalMass_section hν hr j)
  let L₁ := zeroTraceTimeGraphMap (μ := τ) J₁ J 0 i₁ l₁ (cirLightCenteredMass_comp_subtype hν hr j)
  let d := Real.sqrt (1+ν/(ν-1))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hi₀ : ‖i₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (one_mul _).symm.le
  have hi₁ : ‖i₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (one_mul _).symm.le
  have hp₀ : ‖p₀‖ ≤ d := by
    refine ContinuousLinearMap.opNorm_le_bound _ hd fun x => ?_
    change ‖P x‖ ≤ d*‖x‖
    exact (P).le_of_opNorm_le (norm_cirClosedConstantMeanLift_light_le hν hr j) x
  have hp₁ : ‖p₁‖ ≤ 1+d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    change ‖(ContinuousLinearMap.id ℝ V-P) x‖ ≤ (1+d)*‖x‖
    exact (ContinuousLinearMap.id ℝ V-P).le_of_opNorm_le (norm_cirClosedConstantCenter_light_le hν hr j) x
  have hl₀ : ‖l₀‖ ≤ d := (norm_dual_precompose_le p₀).trans hp₀
  have hl₁ : ‖l₁‖ ≤ 1+d := (norm_dual_precompose_le p₁).trans hp₁
  have h₀ : ‖L₀‖ ≤ 1+d := (norm_zeroTraceTimeGraphMap_le J₀ J 0 i₀ l₀ _).trans
    (max_le (hi₀.trans (by linarith)) (hl₀.trans (by linarith)))
  have h₁ : ‖L₁‖ ≤ 1+d := (norm_zeroTraceTimeGraphMap_le J₁ J 0 i₁ l₁ _).trans
    (max_le (hi₁.trans (by linarith)) hl₁)
  refine ContinuousLinearMap.opNorm_le_bound E.symm.toContinuousLinearMap (by positivity) fun x => ?_
  change ‖L₀ x.1+L₁ x.2‖ ≤ (2+2*d)*‖x‖
  calc
    _ ≤ ‖L₀ x.1‖+‖L₁ x.2‖ := norm_add_le _ _
    _ ≤ (1+d)*‖x‖+(1+d)*‖x‖ := add_le_add
      ((L₀.le_of_opNorm_le h₀ x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity)))
      ((L₁.le_of_opNorm_le h₁ x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (by positivity)))
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
