/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFullWeightAgreement
import DufetelleMath.MathematicalFinance.CIRMovingFullLightInverse
import Foundations.Analysis.DiagonalOrbitEquivalence

/-! Bounded diagonal equivalence for the unpenalized light equation. The rank term acts on the physical deviation. -/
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

local notation "A₀" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "F" => cirMovingFullLightRank hν hr j s d hT'
local notation "K" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ

noncomputable def cirMovingLightDiagonal (t : Θ) : V →L[ℝ] Y :=
  A₀ t - F t

def HasCIRMovingLightDiagonal : Prop :=
  HasUniformOrbitInverse hT J (cirMovingLightDiagonal hν hr j s d hT') K

theorem exists_cirMovingLightDiagonal (p : CIRMovingScalarData j s d) (hξ : 0 < ξ)
    (h : HasCIRMovingPricePath s d) (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingLightDiagonal hν hr j s d hT hT' := by
  have he := cirMovingFullLightRank_eq hν hr j s d hT'
  have hf (u : V) : Continuous (fun t => F t u) :=
    (continuous_cirMovingFullRankPath_apply hν hr j s d hT hT' false h u).congr
      (fun t => DFunLike.congr_fun (congrFun he.symm t) u)
  have hn (t : Θ) : ‖F t‖ ≤ cirMovingFullRankBudget hν hr false a₁ B :=
    (congrArg (fun z : V →L[ℝ] Y => ‖z‖) (congrFun he t)).trans_le
      (norm_cirMovingFullRankPath_le hν hr j s d hT' false t)
  exact hasUniformOrbitInverse_of_feedback hT J A₀ F
    (continuous_cirMovingLightLocalPath_apply hν hr j s d hT hT' h)
    (norm_cirMovingLightLocalPath_le hν hr j s d hT')
    hf hn (exists_cirMovingFullLightInverse hν hr j s d hT hT' p hξ h hc)

end DufetelleMath.MathematicalFinance
