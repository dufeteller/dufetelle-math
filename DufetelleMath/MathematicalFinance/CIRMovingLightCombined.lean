/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightPath
import DufetelleMath.MathematicalFinance.CIRMovingLightPenalty

/-! Continuity on each spatial vector for the extended light equation. -/

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

private theorem continuous_penalty_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [TopologicalSpace ι] (W : Submodule ℝ V) (P : V →L[ℝ] W)
    (F : ι → V →L[ℝ] V →L[ℝ] ℝ) (D : ι → V →L[ℝ] V)
    (c : ℝ) (u : V) (hf : Continuous (fun t => F t u)) (hd : Continuous D) :
    Continuous (fun t => submodulePenaltyForm W (F t) (P.comp (D t)) c u) := by
  let I : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  let Q := (ContinuousLinearMap.compL ℝ V W ℝ).flip
  have hp := (continuous_const (y := P)).clm_comp hd
  have hi := I.continuous.comp (hp.clm_apply (continuous_const (y := u)))
  exact hf.add ((continuous_const (y := c)).smul ((Q.continuous.comp hp).clm_apply hi))

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "c₀" => cirMovingLightPenalty hν hr a₀ a₁ r B ξ

noncomputable def cirMovingLightPath (t : Icc (0:ℝ) T) : V →L[ℝ] Y :=
  cirMovingExtendedLightForm hν hr j (s t) (d t) t.2.1 (t.2.2.trans hT')

include hT in
theorem continuous_cirMovingLightPath_apply (h : HasCIRMovingPricePath s d) (u : V) :
    Continuous (fun t => cirMovingLightPath hν hr j s d hT' t u) := by
  let α (t : Icc (0:ℝ) T) := R-L*(t:ℝ)
  have hc : Continuous α :=
    continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have ht (t : Icc (0:ℝ) T) := cirMovingCommonTilt_range hν hr (s t) t.2.1
    (t.2.2.trans hT')
  let F (t : Icc (0:ℝ) T) := cirMovingCorrectedForm hν hr j false (s t) ξ (d t)
    (α t) (ht t).1.le (ht t).2.2.2 + (L/2) • P
  let D (t : Icc (0:ℝ) T) := cirEnergyGraph_inverseTilt hν hr (j:ℝ) false (α t) (ht t).1.le
  have hf : Continuous (fun t => F t u) :=
    (continuous_cirMovingCorrectedForm_light hν hr j ξ α
      (fun t => (ht t).1.le) (fun t => (ht t).2.2.2) h ⟨0,le_rfl,hT⟩ hc u).add
      (continuous_const (y := (L/2) • (P u)))
  have hd : Continuous D := by
    let s₀ := s ⟨0,le_rfl,hT⟩
    have hr₀ : 0 < R := (cirMovingPrincipalRadius_range hν hr s₀.positive
      ((s₀.bounds 0).1.trans (s₀.bounds 0).2) s₀.gap).1
    have hi (t : Icc (0:ℝ) T) : α t ∈ Icc (R/2) R := ⟨(ht t).2.1,(ht t).2.2.1⟩
    exact continuous_of_tilt_bound hc fun t v =>
      (norm_cirEnergyGraph_inverseTilt_sub_le hν hr (j:ℝ) false (half_pos hr₀)
        (hi t) (hi v)).trans_eq (mul_comm _ _)
  exact continuous_penalty_apply (cirConstantMarginalGraph hν hr (j:ℝ) false)
    (cirConstantMarginalProjection hν hr (j:ℝ) false) F D c₀ u hf hd

end DufetelleMath.MathematicalFinance
