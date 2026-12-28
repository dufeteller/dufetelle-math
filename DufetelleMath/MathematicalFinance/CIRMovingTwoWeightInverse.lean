/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeightAgreement
import Foundations.Analysis.TriangularOrbitInverse

/-! The two-weight centered inverse on a single localization band for
the moving-weight problem at order zero. -/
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
local notation "Src" => IsCIRMovingCenteredLoad hν hr j s hT hT'
local notation "K₀" => cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ
local notation "C" => cirMovingRankLoadBudget hν hr true a₁ B

/-- One continuous linear operator gives both solutions. It is causal
and has uniform estimates on every initial interval. For compatible
loads with centered light component, both equations hold and their
closed energy fields agree after restriction to the light measure. -/
def HasCIRMovingTwoWeightInverse : Prop :=
  HasTriangularOrbitInverse hT (J[false]) (J[true]) B₁ F₁ Src Sol
    (CIRMovingCompatibleLoads j) (CIRMovingWeightAgreement hν hr j) K₀ K₁ C

theorem exists_cirMovingTwoWeightInverse (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d)
    (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingTwoWeightInverse hν hr j s d hT hT' := by
  have hex := exists_cirMovingLightInverse hν hr j s d hT hT' hξ h hc
  let L₀ := Classical.choose hex
  have hr₀ := (Classical.choose_spec hex).2
  have h₁ := exists_cirMovingHeavyForcedInverse hν hr j s d hT hT' hξ h
  have hm := cirMovingWeightAgreement hν hr j s d hT hT' hξ h
  exact exists_triangularOrbitInverse hT (J[false]) (J[true]) B₁ F₁ Src Sol
    (CIRMovingCompatibleLoads j) (CIRMovingWeightAgreement hν hr j) L₀
    hr₀.1 hr₀.2.1 hr₀.2.2 h₁ hm

end DufetelleMath.MathematicalFinance
