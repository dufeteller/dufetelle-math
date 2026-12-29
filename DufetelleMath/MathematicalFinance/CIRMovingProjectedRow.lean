/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingProjectedSource
import DufetelleMath.MathematicalFinance.CIRMovingPrescribedMarginal
import Foundations.Analysis.ProjectedBalance

/-! Scalar equation and damped marginal row for a common prescribed load. -/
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

def IsCIRMovingProjectedRow (f : Lp Y 2 τ) (l : G₀) : Prop :=
  ∀ᵐ t ∂τ, R₀ (π₀ t) (f t) = l.val.2 t + B₁ (π₀ t) (l.val.1 t)

def CIRMovingProjectedRowIff : Prop :=
  ∀ (f : Lp Y 2 τ) (u : G) (l : G₀), IsForcedOrbitSolution hT J A N f l.val.1 u →
    (IsCIRMovingProjectedRow hν hr j s d hT hT' p f l ↔
      IsCIRMovingDampedRow hν hr j s d hT hT' u l)

theorem cirMovingProjectedRow_iff (hc : HasCIRMovingCovariance s d ν rate ξ) :
    CIRMovingProjectedRowIff hν hr j s d hT hT' p := by
  intro f u l hu
  apply Filter.eventually_congr
  filter_upwards [hu] with t ht
  let z := π₀ t
  let w := l.val.1 t
  exact submoduleTestAdjoint_balance W (D z) (f t) (u.val.2 t + A z (u.val.1 t))
    (N z w) (l.val.2 t) (B₁ z w) (fun v => b z * inner ℝ w v) ht
    (cirMovingMarginalSource_on_test hν hr j s d hT' p hc z w)

end DufetelleMath.MathematicalFinance
