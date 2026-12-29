/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingProjectedRow
import DufetelleMath.MathematicalFinance.CIRMovingFullLightEquation

/-! Eliminating the auxiliary graph and the penalty in both directions. -/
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

local notation "Sol" => IsCIRMovingFullLightSolution hν hr j s d hT hT'

def CIRMovingProjectedEquivalence : Prop :=
  ∀ (f : Lp Y 2 τ) (u : G), IsProjectedOrbitSolution hT J J₀ A B₁ R₀ N f u ↔ Sol f u

theorem cirMovingProjectedEquivalence (hξ : 0 < ξ) (hc : HasCIRMovingCovariance s d ν rate ξ) :
    CIRMovingProjectedEquivalence hν hr j s d hT hT' p := by
  intro f u
  have he := cirMovingProjectedRow_iff hν hr j s d hT hT' p hc f u
  have hs := cirMovingFullLightSolution_of_observation hν hr j s d hT hT' f u
  constructor
  · intro hm
    let l := Classical.choose hm
    have hl := Classical.choose_spec hm
    have hd := (he l hl.2).mp hl.1
    have hq := cirMovingPrescribedMarginal hν hr j s d hT hT' hξ hc u l hd
    exact (hs l hq).mp hl.2
  · intro hu
    have hex := exists_cirMovingMarginalGraph hν hr j s hT hT'
    let l := Classical.choose hex u
    have hl : IsCIRMovingMarginalGraph hν hr j s hT hT' u l := Classical.choose_spec hex u
    have hf := (hs l hl).mpr hu
    have hd := cirMovingDampedRow hν hr j s d hT hT' hc u l hl
    exact ⟨l,(he l hf).mpr hd,hf⟩

end DufetelleMath.MathematicalFinance
