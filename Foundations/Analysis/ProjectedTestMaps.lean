/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProjectedOrbitInverse

/-! Adjoint maps for moving tests and for a prescribed penalty term. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V)

local notation "Y" => (V →L[ℝ] ℝ)
local notation "Z" => ((W : Type _) →L[ℝ] ℝ)

noncomputable local instance projectedSubspaceGroup : NormedAddCommGroup (W : Type _) := W.normedAddCommGroup
noncomputable local instance projectedSubspaceSpace : NormedSpace ℝ (W : Type _) := W.normedSpace

noncomputable def submoduleTestAdjoint (D : V →L[ℝ] V) : Y →L[ℝ] Z :=
  (ContinuousLinearMap.compL ℝ W V ℝ).flip (D.comp W.subtypeL)

theorem norm_submoduleTestAdjoint_le (D : V →L[ℝ] V) :
    ‖submoduleTestAdjoint W D‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖y (D v.val)‖ ≤ _
  refine (y.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (D.le_opNorm v.val) (norm_nonneg _)).trans_eq ?_)
  rw [← mul_assoc,mul_comm ‖y‖]
  rfl

theorem continuous_submoduleTestAdjoint {ι : Type*} [TopologicalSpace ι] {D : ι → V →L[ℝ] V}
    (hD : Continuous D) : Continuous (fun t => submoduleTestAdjoint W (D t)) :=
  (ContinuousLinearMap.compL ℝ W V ℝ).flip.continuous.comp
    (hD.clm_comp (continuous_const (y := W.subtypeL)))

noncomputable def submodulePenaltySource (P : V →L[ℝ] W) (c : ℝ) : W →L[ℝ] Y :=
  c • ((ContinuousLinearMap.compL ℝ V W ℝ).flip P).comp (innerSL ℝ)

theorem submodulePenaltySource_apply (P : V →L[ℝ] W) (c : ℝ) (u : W) (v : V) :
    submodulePenaltySource W P c u v = c * ⟪u,P v⟫_ℝ := rfl

theorem norm_submodulePenaltySource_le (P : V →L[ℝ] W) (c : ℝ) :
    ‖submodulePenaltySource W P c‖ ≤ |c| * ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [submodulePenaltySource_apply,norm_mul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm u (P v)).trans
    (mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg _))) (abs_nonneg c)).trans_eq ?_
  ring

theorem continuous_submodulePenaltySource {ι : Type*} [TopologicalSpace ι] {P : ι → V →L[ℝ] W}
    (hP : Continuous P) (c : ℝ) : Continuous (fun t => submodulePenaltySource W (P t) c) :=
  (continuous_const (y := c)).smul
    (((ContinuousLinearMap.compL ℝ V W ℝ).flip.continuous.comp hP).clm_comp
      (continuous_const (y := innerSL ℝ (E := W))))

end DufetelleMath.Analysis
