/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFullLightEquation
import Foundations.Analysis.ContinuousOrbitAction

/-! Feedback on the physical centered component, with either target measure. -/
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

local notation "Z" => ((W).subtypeL.comp (Q))

noncomputable def cirMovingPhysicalDeviation (t : Θ) : V →L[ℝ] V :=
  D t - (Z).comp (D t)

local notation "E" => cirMovingPhysicalDeviation hν hr j s hT'

theorem norm_cirMovingPhysicalDeviation_le (t : Θ) :
    ‖E t‖ ≤ cirMovingVerticalBudget ν rate + cirMovingObservationBudget ν rate := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hv : ‖D t‖ ≤ cirMovingVerticalBudget ν rate :=
    norm_cirEnergyGraph_inverseTilt_uniform_le hν hr (j:ℝ) false ht.1.le ht.2.2.2
  have hm := norm_cirMovingCenteredObservation_light_le hν hr (j:ℝ) ht.1.le ht.2.2.2
  have hm' : ‖(Z).comp (D t)‖ ≤ cirMovingObservationBudget ν rate :=
    ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hm)
      (fun u => ((Q).comp (D t)).le_of_opNorm_le hm u)
  exact (norm_sub_le _ _).trans (add_le_add hv hm')

include hT in
theorem continuous_cirMovingPhysicalDeviation_apply (u : V) :
    Continuous (fun t => E t u) := by
  have hc := (continuous_cirMovingTestPath hν hr j s hT hT').clm_apply (continuous_const (y := u))
  exact hc.sub ((Z).continuous.comp hc)

variable (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) heavy)]
local notation "H" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate (j:ℝ) heavy) : Type)
local notation "Y₁" => (H →L[ℝ] ℝ)

noncomputable def cirMovingPhysicalRankPath (t : Θ) : V →L[ℝ] Y₁ :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingPhysicalRankLoad hν hr (j:ℝ) heavy (s t) (d t) (R-L*t) ht.2.2.2

local notation "F" => cirMovingPhysicalRankPath hν hr j s d hT' heavy

noncomputable def cirMovingFullRankPath (t : Θ) : V →L[ℝ] Y₁ :=
  (F t).comp (E t)

noncomputable def cirMovingFullRankBudget (heavy : Bool) (a₁ B : ℝ) :=
  cirMovingRankLoadBudget hν hr heavy a₁ B *
    (cirMovingVerticalBudget ν rate + cirMovingObservationBudget ν rate)

local notation "G₁" => cirMovingFullRankPath hν hr j s d hT' heavy

theorem norm_cirMovingPhysicalRankPath_le (t : Θ) :
    ‖F t‖ ≤ cirMovingRankLoadBudget hν hr heavy a₁ B := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact norm_cirMovingPhysicalRankLoad_le hν hr (j:ℝ) heavy (s t) (d t) (R-L*t) ht.1.le ht.2.2.2

theorem norm_cirMovingFullRankPath_le (t : Θ) :
    ‖G₁ t‖ ≤ cirMovingFullRankBudget hν hr heavy a₁ B :=
  cirMovingComp_norm_le (norm_cirMovingPhysicalRankPath_le hν hr j s d hT' heavy t)
    (norm_cirMovingPhysicalDeviation_le hν hr j s hT' t)

include hT in
theorem continuous_cirMovingFullRankPath_apply (h : HasCIRMovingPricePath s d) (u : V) :
    Continuous (fun t => G₁ t u) := by
  let α (t : Θ) := R-L*(t:ℝ)
  have hc : Continuous α := continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have ht (t : Θ) := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact continuous_orbit_action F (norm_cirMovingPhysicalRankPath_le hν hr j s d hT' heavy)
    (continuous_cirMovingPhysicalRankLoad_apply hν hr (j:ℝ) heavy
      (fun t => (ht t).2.2.2) h ⟨0,le_rfl,hT⟩ hc)
    (continuous_cirMovingPhysicalDeviation_apply hν hr j s hT hT' u)

end DufetelleMath.MathematicalFinance
