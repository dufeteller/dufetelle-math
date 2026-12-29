/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPairedAgreement

/-! A concrete local system on the same pair of flux and time graphs as the higher-order physical inverse, with common diagonal bounds. -/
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
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "U[" b "]" => (Lp ((H[b]) × (H[b])) 2 τ)
local notation "π₀" => projIcc 0 T hT
local notation "D[" b "]" => cirMovingFluxPath (a₀ := a₀) (a₁ := a₁) (r := r) (ξ := ξ) hν hr j b d
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "S" => cirBochnerFluxData_restrictHeavy (T := T) hν hr (j:ℝ)
local notation "J₀" => cirMovingLightDiagonal hν hr j s d hT'
local notation "A₁" => cirMovingHeavyForm hν hr j s d hT'
local notation "F₀" => cirMovingFullLightRank hν hr j s d hT'
local notation "F₁" => cirMovingFullRankPath hν hr j s d hT' true
local notation "M" => cirPhysicalJetMatches (T := T) hν hr (j:ℝ)
local notation "K₀" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ

def IsCIRMovingJetEquation (P : CIRPhysicalJetEquation ν rate (j:ℝ) T) : Prop :=
  IsPairedOrbitEquation hT (J[false]) (J[true]) J₀ A₁ (D[false]) (D[true]) F₁ P

def HasCIRMovingJetResolution : Prop :=
  ∃ P : CIRPhysicalJetEquation ν rate (j:ℝ) T,
    IsCIRMovingJetEquation hν hr j s d hT hT' P ∧
    Nonempty (CIRPhysicalJetResolution hν hr P |K₀| |K₁|)

theorem exists_cirMovingJetResolution (p : CIRMovingScalarData j s d) (hξ : 0 < ξ)
    (h : HasCIRMovingPricePath s d) (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingJetResolution hν hr j s d hT hT' := by
  have he₀ := hasBoundedOrbitInverse_of_uniform hT (J[false]) J₀ (K := K₀)
    (exists_cirMovingLightDiagonal hν hr j s d hT hT' p hξ h hc)
  have he₁ := hasBoundedOrbitInverse_of_pointwise hT (J[true]) A₁ (K := K₁)
    (exists_cirMovingHeavyInverse hν hr j s d hT hT' hξ h)
  have hw := exists_orbitTimeAction hT F₁
    (continuous_cirMovingFullRankPath_apply hν hr j s d hT hT' true h)
    (norm_cirMovingFullRankPath_le hν hr j s d hT' true)
  exact exists_pairedOrbitResolution hT (J[false]) (J[true]) J₀ A₁ (D[false]) (D[true]) F₁ S M
    he₀ he₁ (exists_cirMovingFluxTimeMap hν hr j false s d hT hT' h)
    (exists_cirMovingFluxTimeMap hν hr j true s d hT hT' h) hw
    (cirMovingPairedAgreement hν hr j s d hT hT' hξ h)

end DufetelleMath.MathematicalFinance
