/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingSubmoduleGraph
import DufetelleMath.MathematicalFinance.CIRMovingCenterPropagation
import DufetelleMath.MathematicalFinance.CIRScalarMarginalInverse
import DufetelleMath.MathematicalFinance.CIRTimeGraphMarginalSplit

/-! The original gamma marginal as a bounded map from the conjugated
light time graph to the physical scalar graph. The derivative includes
the compensation from the moving weight. -/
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

def IsCIRMovingMarginalGraph (u : G) (l : G₀) : Prop :=
  ∀ᵐ t ∂τ, l.val.1 t = Q (D (π₀ t) (u.val.1 t)) ∧ ∀ v : U,
    l.val.2 t v = (u.val.2 t + C (u.val.1 t)) (D (π₀ t) v.val)

def HasCIRMovingMarginalGraph : Prop :=
  HasMovingSubmoduleGraph hT S W Q J₀ D C

theorem exists_cirMovingMarginalGraph : HasCIRMovingMarginalGraph hν hr j s hT hT' := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  have hd := continuous_cirMovingTestPath hν hr j s hT hT'
  have hk := cirMovingTestPath_lipschitz hν hr j s hT hT'
  have hp : ∀ (t : Θ) (u : V) (v : U), J₀ (Q (D t u)) v = inner ℝ (S u) (S (D t v.val)) := by
    intro t u v
    have h := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
    have hp := cirMovingCenteredObservation_pivot hν hr (j:ℝ) (R-L*t) h.1.le u v
    exact (cirConstantMarginalGraph_light_mass_eq hν hr (j:ℝ) (Q (D t u)) v).symm.trans hp.symm
  exact exists_movingSubmoduleGraph hT S W Q J₀ D C hd
    (Classical.choose_spec hk) hp (hasDerivAt_cirMovingTestPath hν hr j s hT hT')

end DufetelleMath.MathematicalFinance
