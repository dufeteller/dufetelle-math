/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.KernelSolution
import DufetelleMath.MathematicalFinance.CIRMovingCenterPropagation
import DufetelleMath.MathematicalFinance.CIRMovingExtendedInverse

/-! Removal of the penalty on centered sources. The equation below is
the compensated physical light equation on the fixed graph. -/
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

/-- The load annihilates each moving lift, outside a single null set. -/
def IsCIRMovingCenteredLoad (f : Lp Y 2 τ) : Prop :=
  ∀ᵐ t ∂τ, ∀ v : W, f t (D (π₀ t) v.val) = 0

/-- The unpenalized light form, including the time potential. -/
noncomputable def cirMovingFreeLightForm (t : Θ) : V →L[ℝ] Y :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingCorrectedForm hν hr j false (s t) ξ (d t) (R-L*t) ht.1.le ht.2.2.2 +
    (L/2) • P

local notation "U" => cirMovingFreeLightForm hν hr j s d hT'

/-- The state must be centered at almost every date and solve the
unpenalized equation against all graph tests. -/
def IsCIRMovingLightSolution (f : Lp Y 2 τ) (g : G) : Prop :=
  IsCIRMovingCentered hν hr j s hT hT' g ∧
  f =ᵐ[τ] fun t => g.val.2 t + U (π₀ t) (g.val.1 t)

theorem cirMovingLightForm_of_centered (t : Θ) (u : V) (hu : Q (D t u) = 0) :
    A t u = U t u :=
  cirMovingExtendedLightForm_centered hν hr j (s t) (d t) t.2.1 (t.2.2.trans hT') hu

def CIRMovingLightSolutionIff : Prop :=
  ∀ (E : G ≃L[ℝ] Lp Y 2 τ), IsOrbitEvolution hT J A E →
    ∀ (f : Lp Y 2 τ) (g : G), IsCIRMovingCentered hν hr j s hT hT' g →
    (IsCIRMovingLightSolution hν hr j s d hT hT' f g ↔ E g = f)

theorem cirMovingLightSolution_iff : CIRMovingLightSolutionIff hν hr j s d hT hT' :=
  fun E he f g hg => kernelSolution_iff hT J W Q D A U E he
    (cirMovingLightForm_of_centered hν hr j s d hT') f g hg

def CIRMovingLightSolutionOfLoad : Prop :=
  ∀ (E : G ≃L[ℝ] Lp Y 2 τ), IsOrbitEvolution hT J A E →
    ∀ f : Lp Y 2 τ, IsCIRMovingCenteredLoad hν hr j s hT hT' f →
      IsCIRMovingLightSolution hν hr j s d hT hT' f (E.symm f)

theorem cirMovingLightSolution_of_load
    (hξ : 0 < ξ) (hc : HasCIRMovingCovariance s d ν rate ξ) :
    CIRMovingLightSolutionOfLoad hν hr j s d hT hT' :=
  fun E he f hf => kernelSolution_of_load hT J W Q D A U E he
    (cirMovingLightForm_of_centered hν hr j s d hT')
    (cirMovingCenterPropagation hν hr j s d hT hT' hξ hc) f hf

end DufetelleMath.MathematicalFinance
