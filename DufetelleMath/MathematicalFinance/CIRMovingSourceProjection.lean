/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProjectedTestMaps
import DufetelleMath.MathematicalFinance.CIRMovingMarginalGraph

/-! The scalar source is obtained by testing against inverse-tilted
constant lifts. The penalty uses the transposed moving observation. -/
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
local notation "Z" => (U →L[ℝ] ℝ)

noncomputable def cirMovingSourceProjection (t : Θ) : Y →L[ℝ] Z :=
  submoduleTestAdjoint W (D t)

noncomputable def cirMovingPenaltySource (t : Θ) : U →L[ℝ] Y :=
  submodulePenaltySource W ((Q).comp (D t)) c₀

local notation "R₀" => cirMovingSourceProjection hν hr j s hT'
local notation "K" => cirMovingPenaltySource hν hr j s hT'

theorem norm_cirMovingSourceProjection_le (t : Θ) :
    ‖R₀ t‖ ≤ cirMovingVerticalBudget ν rate := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact (norm_submoduleTestAdjoint_le W (D t)).trans
    (norm_cirEnergyGraph_inverseTilt_uniform_le hν hr (j:ℝ) false ht.1.le ht.2.2.2)

theorem norm_cirMovingPenaltySource_le (t : Θ) :
    ‖K t‖ ≤ |c₀| * cirMovingObservationBudget ν rate := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact (norm_submodulePenaltySource_le W ((Q).comp (D t)) c₀).trans
    (mul_le_mul_of_nonneg_left (norm_cirMovingCenteredObservation_light_le hν hr (j:ℝ)
      ht.1.le ht.2.2.2) (abs_nonneg _))

include hT in
theorem continuous_cirMovingSourceProjection : Continuous R₀ :=
  continuous_submoduleTestAdjoint W (continuous_cirMovingTestPath hν hr j s hT hT')

include hT in
theorem continuous_cirMovingPenaltySource : Continuous K :=
  continuous_submodulePenaltySource W ((continuous_const (y := Q)).clm_comp
    (continuous_cirMovingTestPath hν hr j s hT hT')) c₀

open private scaled_inner from DufetelleMath.MathematicalFinance.CIRMovingPenaltyTest

theorem cirMovingPenaltySource_on_test (t : Θ) (u v : U) :
    K t u (D t v.val) = b t * inner ℝ u v := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  let α := R-L*t
  have he : Q (D t (D t v.val)) = ((rate/(rate+α))^ν) • v :=
    cirMovingCenteredObservation_inverseTilt_section hν hr (j:ℝ) false α ht.1.le v
  change c₀ * inner ℝ u (Q (D t (D t v.val))) = c₀ * ((rate/(rate+α))^ν) * inner ℝ u v
  rw [he]
  exact scaled_inner _ _ u v

end DufetelleMath.MathematicalFinance
