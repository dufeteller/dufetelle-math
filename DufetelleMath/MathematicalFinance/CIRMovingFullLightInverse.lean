/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingProjectedEquivalence
import DufetelleMath.MathematicalFinance.CIRMovingScalarInverse
import DufetelleMath.MathematicalFinance.CIRMovingMarginalForced

/-! Causal zero-trace light inverse for arbitrary physical dual loads. The same bound applies at every center and on all initial intervals. -/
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
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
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

noncomputable def cirMovingFullLightBudget (a₀ a₁ r B ξ : ℝ) :=
  let T₀ := cirMovingCommonDuration hν hr a₀ a₁ r B ξ
  let k := cirMovingScalarBudget a₀ a₁ B T₀
  |cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ| *
    (1+|cirMovingMarginalSourceBudget hν hr a₀ a₁ r B ξ| *
      (|k| * cirMovingVerticalBudget ν rate))

local notation "K" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ

def HasCIRMovingFullLightInverse : Prop :=
  HasCausalGraphInverse J Sol K

include p in
theorem exists_cirMovingFullLightInverse (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d)
    (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingFullLightInverse hν hr j s d hT hT' := by
  have hb := exists_cirMovingScalarInverse hν hr j s d hT p hT'
  have ha := exists_cirMovingMarginalForcedInverse hν hr j s d hT hT' hξ h
  have he := exists_projectedOrbitInverse hT J J₀ A B₁ R₀ N
    (a := cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ)
    (b := cirMovingScalarBudget a₀ a₁ B (cirMovingCommonDuration hν hr a₀ a₁ r B ξ))
    (d := cirMovingMarginalSourceBudget hν hr a₀ a₁ r B ξ)
    hb ha (continuous_cirMovingSourceProjection hν hr j s hT hT')
    (norm_cirMovingSourceProjection_le hν hr j s hT')
  exact HasCausalGraphInverse.congr J (Q := Sol) he
    (cirMovingProjectedEquivalence hν hr j s d hT hT' p hξ hc)

end DufetelleMath.MathematicalFinance
