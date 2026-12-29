/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSourceProjection
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankLoad

/-! The prescribed marginal enters the extended light equation through
the penalty source minus the physical rank correction. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
attribute [local instance] cirScalarMarginalFixedGroup cirScalarMarginalFixedSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "W" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "Q" => cirConstantMarginalProjection hν hr (j : ℝ) false
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "b" => cirMovingMarginalDamping hν hr a₀ a₁ r B ξ
local notation "U" => (W : Type)
local notation "J₀" => cirScalarMarginalMass hν hr (j:ℝ)
local notation "G₀" => zeroTraceTimeGraph (μ := τ) J₀ 0
local notation "C" => (L/2) • P
local notation "M" => (cirClosedEnergyMarginal hν hr (j:ℝ) false).comp (W).subtypeL

local notation "c₀" => cirMovingLightPenalty hν hr a₀ a₁ r B ξ
local notation "K" => cirMovingPenaltySource hν hr j s hT'
local notation "R₀" => cirMovingRankLoadBudget hν hr false a₁ B

noncomputable def cirMovingMarginalRank (t : Θ) : V →L[ℝ] Y :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingPhysicalRankLoad hν hr (j:ℝ) false (s t) (d t) (R-L*t) ht.2.2.2

local notation "F" => cirMovingMarginalRank hν hr j s d hT'

noncomputable def cirMovingMarginalSource (t : Θ) : U →L[ℝ] Y :=
  K t - (F t).comp (W).subtypeL

noncomputable def cirMovingMarginalSourceBudget (a₀ a₁ r B ξ : ℝ) :=
  |cirMovingLightPenalty hν hr a₀ a₁ r B ξ| * cirMovingObservationBudget ν rate +
    cirMovingRankLoadBudget hν hr false a₁ B

local notation "N" => cirMovingMarginalSource hν hr j s d hT'

theorem norm_cirMovingMarginalSource_le (t : Θ) :
    ‖N t‖ ≤ cirMovingMarginalSourceBudget hν hr a₀ a₁ r B ξ := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hk := norm_cirMovingPenaltySource_le hν hr j s hT' t
  have hf : ‖F t‖ ≤ R₀ := norm_cirMovingPhysicalRankLoad_le hν hr (j:ℝ) false
    (s t) (d t) (R-L*t) ht.1.le ht.2.2.2
  have h₀ : ‖(F t).comp (W).subtypeL‖ ≤ R₀ :=
    ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (F t)).trans hf)
      (fun u => (F t).le_of_opNorm_le hf u.val)
  exact (norm_sub_le (K t) ((F t).comp (W).subtypeL)).trans (add_le_add hk h₀)

include hT in
theorem continuous_cirMovingMarginalSource_apply (h : HasCIRMovingPricePath s d) (u : U) :
    Continuous (fun t => N t u) := by
  let α (t : Θ) := R-L*(t:ℝ)
  have hc : Continuous α := continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have ht (t : Θ) := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have ha := (continuous_cirMovingPenaltySource hν hr j s hT hT').clm_apply (continuous_const (y := u))
  have hb := continuous_cirMovingPhysicalRankLoad_apply hν hr (j:ℝ) false
    (fun t => (ht t).2.2.2) h ⟨0,le_rfl,hT⟩ hc u.val
  exact ha.sub hb

end DufetelleMath.MathematicalFinance
