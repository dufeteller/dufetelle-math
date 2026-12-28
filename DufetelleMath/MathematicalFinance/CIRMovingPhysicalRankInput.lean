/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankLoad
import DufetelleMath.MathematicalFinance.CIRMovingTiltMoments

/-! The correction on an arbitrary light state uses the two moments
of its physical representative. Subtracting the scalar marginal thus
recovers the feedback of the centered part. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ₀ 1

local notation "Z" => cirEnergyGraph_inverseTilt hν hr j false α ha
local notation "L" => cirMovingRankSection hν hr j heavy α (by linarith)
local notation "Q" => cirMovingRankObservation hν hr j false 0 le_rfl
local notation "R" => cirMovingStateRankLift hν hr j heavy d α hb
local notation "P" => cirMovingStateMoment hν hr j false 0 le_rfl

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] in
theorem cirPivotInverseTilt_zero (u : H) :
    cirPivotInverseTilt hν j heavy 0 le_rfl u = u := by
  apply Lp.ext
  filter_upwards [cirPivotInverseTilt_ae hν j heavy 0 le_rfl u] with z h
  simpa only [neg_zero,zero_div,zero_mul,Real.exp_zero,one_mul] using h

theorem cirEnergyGraph_inverseTilt_zero (u : V₀) :
    cirEnergyGraph_inverseTilt hν hr j false 0 le_rfl u = u := by
  apply cirClosedEnergyGraph_state_injective hν hr j false
  rw [cirEnergyGraph_inverseTilt_state,cirPivotInverseTilt_zero]

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] in
theorem cirMovingPhysicalRank_inverseTilt (i : ℤ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate (i:ℝ) false)) :
    cirMovingPhysicalRank hν hr (i:ℝ) heavy s d α hb
      (cirEnergyGraph_inverseTilt hν hr (i:ℝ) false α ha u) =
    cirMovingRankTransfer hν hr (i:ℝ) heavy s d α ha hb u := by
  let v := cirEnergyGraph_inverseTilt hν hr (i:ℝ) false α ha u
  let f := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (i:ℝ) false) 1
  let g := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (i:ℝ) false) 0
  have hf : cirMovingRankObservation hν hr (i:ℝ) false 0 le_rfl (f v) =
      cirMovingRankObservation hν hr (i:ℝ) false α ha (f u) := by
    rw [cirMovingRankObservation_horizontal hν hr i false 0 le_rfl v,
      cirEnergyGraph_inverseTilt_zero,cirMovingRankObservation_horizontal hν hr i false α ha u]
  have hg : cirMovingStateMoment hν hr (i:ℝ) false 0 le_rfl (g v) =
      cirMovingStateMoment hν hr (i:ℝ) false α ha (g u) := by
    rw [cirMovingStateMoment_inverseTilt hν hr i false 0 le_rfl v,
      cirEnergyGraph_inverseTilt_zero,cirMovingStateMoment_inverseTilt hν hr i false α ha u]
  let m := cirEnergyMeasure ν rate (i:ℝ) heavy
  let l := cirMovingRankSection hν hr (i:ℝ) heavy α (by linarith)
  let r₀ := cirMovingStateRankLift hν hr (i:ℝ) heavy d α hb
  exact congrArg₂ (· + ·) (congrArg (fun z => s.halfMap m (l z)) hf) (congrArg r₀ hg)

end DufetelleMath.MathematicalFinance
