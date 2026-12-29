/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetOfGraphPaths
import DufetelleMath.MathematicalFinance.CIRMovingShiftEquation
import DufetelleMath.MathematicalFinance.CIRMovingShiftOrigin
import DufetelleMath.MathematicalFinance.CIRPairedOrbitTranslation

/-! Realizations of the translated moving operators yield translated solutions for every paired flux input. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirPhysicalJetTimeGroup cirPhysicalJetTimeSpace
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

local notation "L₀[" h "]" => cirMovingTranslatedLight hν hr j s d hT' h
local notation "L₁[" h "]" => cirMovingTranslatedHeavy hν hr j s d (ξ := ξ) h
local notation "L₂[" h "]" => cirMovingTranslatedRank hν hr j s d hT' h
local notation "Load[" h "," b "]" => cirMovingTranslatedFlux (a₀ := a₀) (a₁ := a₁) (r := r)
  (ξ := ξ) hν hr j d h b

def IsCIRMovingTranslatedPair (W : CIRPhysicalJetPaths ν rate (j:ℝ) T) : Prop :=
  ∀ h, IsPairedOrbitEquation hT (J[false]) (J[true]) L₀[h] L₁[h]
    (Load[h,false]) (Load[h,true]) L₂[h] (W.atShift h)

theorem cirMovingGraphTranslation {P : CIRPhysicalJetEquation ν rate (j:ℝ) T}
    (hp : IsCIRMovingJetEquation hν hr j s d hT hT' P)
    {W : CIRPhysicalJetPaths ν rate (j:ℝ) T}
    (hw : IsCIRMovingTranslatedPair hν hr j s d hT hT' W) :
    IsCIRPhysicalJetTranslation hν hr P W := by
  exact pairedOrbitTranslation hT (J[false]) (J[true]) J₀ A₁ (D[false]) (D[true]) F₁
    (P := P) hp W (fun h => L₀[h]) (fun h => L₁[h]) (fun h => Load[h,false])
    (fun h => Load[h,true]) (fun h => L₂[h]) hw
    (cirMovingTranslatedLight_zero hν hr j s d hT') (cirMovingTranslatedHeavy_zero hν hr j s d hT')
    (cirBochnerPriceShiftFluxPair (T := T) hν hr (j:ℝ) false)
    (cirBochnerPriceShiftFluxPair (T := T) hν hr (j:ℝ) true)
    (cirZeroTracePriceShift (T := T) hν hr (j:ℝ) false)
    (cirZeroTracePriceShift (T := T) hν hr (j:ℝ) true)
    (fun h => cirMovingShiftEquation hν hr j s d hT hT' h)

end DufetelleMath.MathematicalFinance
