/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTestPath
import Foundations.Analysis.MovingSubmoduleKernel

/-! The original-gamma constraint propagates under the compensated
light evolution with a marginal penalty. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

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

/-- The covariance coordinate in the drift equals the horizontal
diffusion coefficient of the mixed derivative after normalization. -/
def HasCIRMovingCovariance (ν rate ξ : ℝ) : Prop :=
  ∀ t x, (d t).c x / Real.sqrt (rate/ν) = (s t).ρ x * Real.sqrt ((s t).a x) * ξ

/-- Centering is formulated with the original law after inverse tilt. -/
def IsCIRMovingCentered (g : G) : Prop :=
  ∀ᵐ t ∂τ, Q (D (π₀ t) (g.val.1 t)) = 0

def HasCIRMovingCenterPropagation : Prop :=
  ∀ g : G, (∀ᵐ t ∂τ, ∀ v : W,
    (g.val.2 t + A (π₀ t) (g.val.1 t)) (D (π₀ t) v.val) = 0) →
      IsCIRMovingCentered hν hr j s hT hT' g

theorem cirMovingCenterPropagation (hξ : 0 < ξ) (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingCenterPropagation hν hr j s d hT hT' := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let _ : CompleteSpace W := completeSpace_cirConstantMarginalGraph hν hr (j:ℝ) false
  have hd := continuous_cirMovingTestPath hν hr j s hT hT'
  have hb := continuous_cirMovingMarginalDamping hν hr s hT'
  have hp (t : Θ) : 0 ≤ b t := cirMovingMarginalDamping_nonneg hν hr j (s t) (d t)
    t.2.1 (t.2.2.trans hT') hξ
  have hk := cirMovingTestPath_lipschitz hν hr j s hT hT'
  intro g hg
  refine zeroTrace_movingSubmoduleKernel hT S W Q D (fun t => b t) A ((L/2) • P)
    (cirConstantMarginalGraph_state_injective hν hr (j:ℝ) false) hd hb hp
    (Classical.choose_spec hk) ?_ (hasDerivAt_cirMovingTestPath hν hr j s hT hT') ?_ g hg
  · intro t u v
    have h := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
    exact cirMovingCenteredObservation_pivot hν hr (j:ℝ) (R-L*t) h.1.le u v
  · intro t u v
    exact cirMovingExtendedLightForm_constantTest hν hr j (s t) (d t)
      t.2.1 (t.2.2.trans hT') (hc t) u v

end DufetelleMath.MathematicalFinance
