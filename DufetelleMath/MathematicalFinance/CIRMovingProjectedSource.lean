/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPriceClasses
import DufetelleMath.MathematicalFinance.CIRMovingMarginalSource

/-! Evaluation of the marginal load on the conjugated price tests. -/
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

attribute [local instance] cirScalarMarginalFormGroup

variable (p : CIRMovingScalarData j s d)

local notation "coeff" => cirCollectedScalarPricePath (j:ℝ) p.a p.D p.L 0
local notation "B₁" => cirScalarMarginalSpatialPath hν hr (j:ℝ) coeff
local notation "R₀" => cirMovingSourceProjection hν hr j s hT'
local notation "N" => cirMovingMarginalSource hν hr j s d hT'

theorem cirMovingMarginalSource_on_test (hc : HasCIRMovingCovariance s d ν rate ξ)
    (t : Θ) (u v : U) :
    N t u (D t v.val) = b t * inner ℝ u v - B₁ t u v := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hk := cirMovingPenaltySource_on_test hν hr j s hT' t u v
  have hf := cirMovingPhysicalRankLoad_scalar hν hr j (s t) ξ (d t) (R-L*t) ht.1.le ht.2.2.2
    (p.a t) (p.D t) (p.c t) (p.L t) (p.variance t) (p.drift t) (p.cross t)
    (p.score t) (hc t) u v
  exact congrArg₂ (· - ·) hk hf

end DufetelleMath.MathematicalFinance
