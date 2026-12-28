/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeightRestriction
import DufetelleMath.MathematicalFinance.CIRMovingLightInverse

/-! Agreement of the local heavy solution with the centered light
solution for compatible physical data in the two moving weights. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "μ[" b "]" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate (μ[b]) : Type)
local notation "X[" b "]" => (Lp (V[b]) 2 τ)
local notation "Y[" b "]" => (Lp ((V[b]) →L[ℝ] ℝ) 2 τ)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ[b]) 0)
local notation "G[" b "]" => zeroTraceTimeGraph (μ := τ) (J[b]) 0
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirMovingWeight_le hν hr (j:ℝ))
local notation "A" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "F" => cirMovingLightRankPath hν hr j s d hT'
local notation "B₁" => cirMovingHeavyForm hν hr j s d hT'
local notation "F₁" => cirMovingHeavyRankPath hν hr j s d hT'
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ

local notation "Sol" => IsCIRMovingLightSolution hν hr j s d hT hT'

/-- The state and both weak derivative coordinates agree in the
smaller measure, as equality in the closed energy graph. -/
def CIRMovingWeightAgreement (u : G[false]) (v : G[true]) : Prop :=
  u.val.1 = (Q).compLpL 2 τ v.val.1

def HasCIRMovingWeightAgreement : Prop :=
  ∀ (f : Y[false]) (g : Y[true]) (u : G[false]) (v : G[true]),
    CIRMovingCompatibleLoads j f g → Sol f u →
    IsForcedOrbitSolution hT (J[true]) B₁ F₁ g u.val.1 v →
    CIRMovingWeightAgreement hν hr j u v

theorem cirMovingWeightAgreement (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    HasCIRMovingWeightAgreement hν hr j s d hT hT' := by
  intro f g u v hc hu hv
  have hex := cirMovingWeightRestriction hν hr j s d hT hT' h f g u.val.1 v hc hv
  let w := Classical.choose hex
  have he : w = u := (cirMovingLightLocalComparison hν hr j s d hT hT' hξ f u w hu).mp
    (Classical.choose_spec hex).1
  exact (congrArg (fun z : G[false] => z.val.1) he.symm).trans (Classical.choose_spec hex).2

end DufetelleMath.MathematicalFinance
