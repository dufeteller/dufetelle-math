/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceLiftedScoreCenters
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianLiftedScoreCenters
import DufetelleMath.MathematicalFinance.CIRStationaryPricePathGarding
import DufetelleMath.MathematicalFinance.CIRLightPhysicalSolveCenter
import DufetelleMath.MathematicalFinance.CIRHeavyPhysicalSolveCenter

/-! Recenter the light and ranked heavy stationary physical flux solves. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance stationaryPriceCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance stationaryPriceCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {a b ν rate T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (ξ : ℝ) (j k : ℤ)
  (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "S[" i "," w "]" => cirClosedEnergyGraph_component ν rate μ[i,w] 0
local notation "J[" i "," w "]" => hilbertPivotMass S[i,w]
local notation "G[" i "," w "]" => (zeroTraceTimeGraph (μ := τ) J[i,w] 0 : Type)
local notation "H[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "F[" i "," w "]" => (Lp (H[i,w] × H[i,w]) 2 τ : Type)
local notation "Z[" w "]" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k w
local notation "A" => ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirStationaryBoundedPriceDriftPath (T := T) ha (zero_le_one.trans hb)
local notation "C" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ
local notation "L[" i "]" => cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) (i : ℝ)
local notation "Q" => (0 : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
local notation "light[" i "," p "]" =>
  cirLightBochnerPriceCoefficient hν hr (i : ℝ) hT (cirBoundedPriceCoefficientPath (i : ℝ) p)
local notation "heavy[" i "," p "]" =>
  cirBochnerPriceCoefficientWeight hν hr (i : ℝ) true hT (cirBoundedPriceCoefficientPath (i : ℝ) p)
local notation "σ[" i "]" => cirStationaryVerticalBochnerTestScore hν (rate := rate) (i : ℝ) true hT

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
/-- The stationary complete light solves with matching fluxes represent the same state after recentering. -/
theorem cirStationaryInitialPriceLightSolve_changeCenter
    (f₀ : F[j,false]) (f₁ : F[k,false]) (g₀ : G[j,false]) (g₁ : G[k,false])
    (hX : ∀ᵐ t ∂τ, (f₀ t).1 =ᵐ[μ[j,false]] (f₁ t).1)
    (hY : ∀ᵐ t ∂τ, (f₀ t).2 =ᵐ[μ[j,false]] (f₁ t).2) :
    let E (i : ℤ) := cirFullLightEvolution hν hr ξ i light[i,A] light[i,D] light[i,C] light[i,L[i]] light[i,Q]
    let R (i : ℤ) (f : F[i,false]) := cirBochnerTranslatedFluxLoad hν hr i false light[i,L[i]] 0 f 0
    Function.Injective (E k) → E j g₀ = R j f₀ → E k g₁ = R k f₁ → Z[false] g₀ = g₁ := by
  have h (f : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) :=
    cirBochnerLightPriceCoeff_changeCenter_ae hν hr hT (j : ℝ) (k : ℝ) f
  have hL := cirStationaryInitialPriceLightOperatorScore_changeCenter_ae hb hν hr hT (j : ℝ) (k : ℝ)
  exact cirFullLightPhysicalSolve_changeCenter hν hr ξ j k hT
    light[j,A] light[j,D] light[j,C] light[j,L[j]] light[j,Q]
    light[k,A] light[k,D] light[k,C] light[k,L[k]] light[k,Q]
    f₀ f₁ g₀ g₁ (h A) (h D) (h C) (h Q) hL hX hY

/-- The stationary ranked heavy solves recenter when the light states and raw fluxes match. -/
theorem cirStationaryInitialPriceRankedHeavySolve_changeCenter
    (f₀ : F[j,true]) (f₁ : F[k,true]) (u₀ : G[j,false]) (u₁ : G[k,false])
    (g₀ : G[j,true]) (g₁ : G[k,true]) (hu : Z[false] u₀ = u₁)
    (hX : ∀ᵐ t ∂τ, (f₀ t).1 =ᵐ[μ[j,true]] (f₁ t).1)
    (hY : ∀ᵐ t ∂τ, (f₀ t).2 =ᵐ[μ[j,true]] (f₁ t).2) :
    let E (i : ℤ) := zeroTraceEvolutionOfClass J[i,true] (cirBochnerTranslatedSpatialForm hν hr ξ i
      true false heavy[i,A] heavy[i,D] heavy[i,C] heavy[i,L[i]] σ[i] heavy[i,Q] 0)
    let R (i : ℤ) (f : F[i,true]) (u : G[i,false]) :=
      cirBochnerTranslatedFluxLoad hν hr i true heavy[i,L[i]] σ[i] f 0+
        cirFullHeavyProjectedBochnerLoad hν hr i heavy[i,A] heavy[i,D] heavy[i,C] heavy[i,L[i]] σ[i] u.val.1
    Function.Injective (E k) → E j g₀ = R j f₀ u₀ → E k g₁ = R k f₁ u₁ → Z[true] g₀ = g₁ := by
  have h (f : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) :=
    cirBochnerPriceCoeff_changeCenter_ae hν hr hT (j : ℝ) (k : ℝ) true f
  have hL := cirStationaryInitialPriceLiftedOperatorScore_changeCenter_ae hb hν hr hT (j : ℝ) (k : ℝ) true
  have hσ := cirStationaryVerticalBochnerTestScore_changeCenter_ae hν hr hT (j : ℝ) (k : ℝ) true
  exact cirHeavyRankedPhysicalSolve_changeCenter hν hr ξ j k hT
    heavy[j,A] heavy[j,D] heavy[j,C] heavy[j,L[j]] σ[j] heavy[j,Q]
    heavy[k,A] heavy[k,D] heavy[k,C] heavy[k,L[k]] σ[k] heavy[k,Q]
    f₀ f₁ u₀ u₁ g₀ g₁ hu (h A) (h D) (h C) hσ (h Q) hL hX hY

end DufetelleMath.MathematicalFinance
