/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftPaths
import DufetelleMath.MathematicalFinance.CIRPairedOrbitShift

/-! Price covariance of the coupled moving equations on the two zero-trace graphs. -/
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

variable (h : ℝ)
local notation "P[" b "]" => cirClosedEnergyGraph_priceShift (zero_lt_one.trans hν) hr (j:ℝ) h b
local notation "Q₀[" b "]" => cirClosedEnergyGraph_priceShiftDual hν hr (j:ℝ) h b
local notation "I[" b "]" => cirPriceShiftFluxPair hν hr (j:ℝ) h b
local notation "L₀" => cirMovingTranslatedLight hν hr j s d hT' h
local notation "L₁" => cirMovingTranslatedHeavy hν hr j s d (ξ := ξ) h
local notation "L₂" => cirMovingTranslatedRank hν hr j s d hT' h
local notation "Load[" b "]" => cirMovingTranslatedFlux (a₀ := a₀) (a₁ := a₁) (r := r)
  (ξ := ξ) hν hr j d h b

def CIRMovingShiftEquation : Prop :=
  ∀ (f : U[false]) (g : U[true]) (u : G[false]) (v : G[true]), IsPairedOrbitSolution hT (J[false]) (J[true]) J₀ A₁ (D[false]) (D[true]) F₁ f g u v →
    IsPairedOrbitSolution hT (J[false]) (J[true]) L₀ L₁ (Load[false]) (Load[true]) L₂
      (cirBochnerPriceShiftFluxPair (T := T) hν hr (j:ℝ) false h f)
      (cirBochnerPriceShiftFluxPair (T := T) hν hr (j:ℝ) true h g)
      (cirZeroTracePriceShift (T := T) hν hr (j:ℝ) false h u)
      (cirZeroTracePriceShift (T := T) hν hr (j:ℝ) true h v)

theorem cirMovingShiftEquation : CIRMovingShiftEquation hν hr j s d hT hT' h := by
  intro f g u v he
  exact pairedOrbitSolution_shift hT (J[false]) (J[true]) J₀ A₁ (D[false]) (D[true]) F₁
    L₀ L₁ (Load[false]) (Load[true]) L₂ (P[false]) (Q₀[false]) (P[true]) (Q₀[true])
    (I[false]) (I[true]) (hilbertPivotMass_comp_cirPriceShift hν hr (j:ℝ) h false)
    (hilbertPivotMass_comp_cirPriceShift hν hr (j:ℝ) h true)
    (cirMovingTranslatedLight_shift hν hr j s d hT' h)
    (cirMovingTranslatedHeavy_shift hν hr j s d hT' h)
    (fun t w => cirMovingFluxLoad_priceShift hν hr j h false (d t) (R-L*t) w)
    (fun t w => cirMovingFluxLoad_priceShift hν hr j h true (d t) (R-L*t) w)
    (cirMovingTranslatedRank_shift hν hr j s d hT' h) f g u v he

end DufetelleMath.MathematicalFinance
