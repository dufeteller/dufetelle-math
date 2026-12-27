/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalSolveCenters
import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveEquations
import DufetelleMath.MathematicalFinance.CIRUniformFluxCenterRepresentatives
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianUniformPairedBudget

/-! The compatible compensated physical solutions of two-weight order-zero flux data. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance compensatedOrderZeroGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance compensatedOrderZeroGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {a b ν rate T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (ξ : ℝ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "S[" i "," w "]" => cirClosedEnergyGraph_component ν rate μ[i,w] 0
local notation "J[" i "," w "]" => hilbertPivotMass S[i,w]
local notation "G[" i "," w "]" => (zeroTraceTimeGraph (μ := τ) J[i,w] 0 : Type)
local notation "H[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "F[" i "," w "]" => (Lp (H[i,w] × H[i,w]) 2 τ : Type)
local notation "A" => ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirGaussianCompensatedDriftPath (T := T) ha hb
local notation "C" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T) ha hb ν ξ (ν/rate))
local notation "L[" i "]" => cirGaussianCompensatedOperatorPriceScorePath (T := T) ha hb (i : ℝ)
local notation "Q" => cirGaussianCompensatedReactionPath (T := T) ha hb
local notation "light[" i "," p "]" =>
  cirLightBochnerPriceCoefficient hν hr (i : ℝ) hT (cirBoundedPriceCoefficientPath (i : ℝ) p)
local notation "heavy[" i "," p "]" =>
  cirBochnerPriceCoefficientWeight hν hr (i : ℝ) true hT (cirBoundedPriceCoefficientPath (i : ℝ) p)
local notation "σ[" i "]" => cirStationaryVerticalBochnerTestScore hν (rate := rate) (i : ℝ) true hT

local notation "Y[" j "," w "]" => (Lp ((cirClosedEnergyGraph ν rate μ[j,w] : Type) →L[ℝ] ℝ) 2 τ : Type)
local notation "E₀[" j "]" => cirFullLightEvolution hν hr ξ (j : ℝ)
  light[j,A] light[j,D] light[j,C] light[j,L[j]] light[j,Q]
local notation "E₁[" j "]" => zeroTraceEvolutionOfClass J[j,true] (cirBochnerTranslatedSpatialForm hν hr ξ (j : ℝ)
  true false heavy[j,A] heavy[j,D] heavy[j,C] heavy[j,L[j]] σ[j] heavy[j,Q] 0)
local notation "R₀[" j "," f "]" => cirBochnerTranslatedFluxLoad hν hr (j : ℝ) false light[j,L[j]] 0 f 0
local notation "R₁[" j "," f "," u "]" => cirBochnerTranslatedFluxLoad hν hr (j : ℝ) true heavy[j,L[j]] σ[j] f 0+
  cirFullHeavyProjectedBochnerLoad hν hr (j : ℝ) heavy[j,A] heavy[j,D] heavy[j,C] heavy[j,L[j]] σ[j] (u).val.1

/-- The order-zero complete light and ranked heavy solves of matching flux data glue at every center. -/
theorem exists_cirCompensatedGaussianOrderZeroSolutions
    (f₀ : cirUniformFluxDataFamily (T := T) (zero_lt_one.trans hν) hr false)
    (f₁ : cirUniformFluxDataFamily (T := T) (zero_lt_one.trans hν) hr true)
    (hRestrict : ∀ j : ℤ, cirBochnerFluxData_restrictHeavy (T := T) hν hr (j : ℝ) (f₁.val j) = f₀.val j)
    (inv₀ : ∀ j : ℤ, G[j,false] ≃L[ℝ] Y[j,false]) (inv₁ : ∀ j : ℤ, G[j,true] ≃L[ℝ] Y[j,true])
    (hInv₀ : ∀ j : ℤ, (inv₀ j).toContinuousLinearMap = E₀[j])
    (hInv₁ : ∀ j : ℤ, (inv₁ j).toContinuousLinearMap = E₁[j]) :
    ∃ (g₀ : ∀ j : ℤ, G[j,false]) (g₁ : ∀ j : ℤ, G[j,true]),
      (∀ j : ℤ, E₀[j] (g₀ j) = R₀[j,f₀.val j]) ∧ (∀ j : ℤ, E₁[j] (g₁ j) = R₁[j,f₁.val j,g₀ j]) ∧
      (∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j) = g₀ k) ∧
      (∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k true (g₁ j) = g₁ k) ∧
      (∀ j : ℤ, (g₀ j,g₁ j) =
        cirPhysicalPairedSolveMap hν hr j light[j,L[j]] heavy[j,A] heavy[j,D] heavy[j,C] heavy[j,L[j]] σ[j]
          (inv₀ j) (inv₁ j) (f₁.val j)) := by
  let S (j : ℤ) := cirPhysicalPairedSolveMap hν hr j light[j,L[j]] heavy[j,A] heavy[j,D] heavy[j,C] heavy[j,L[j]] σ[j]
    (inv₀ j) (inv₁ j) (f₁.val j)
  let g₀ (j : ℤ) : G[j,false] := (S j).1
  let g₁ (j : ℤ) : G[j,true] := (S j).2
  have hEq₀ (j : ℤ) : E₀[j] (g₀ j) = R₀[j,f₀.val j] := by
    have h := (cirPhysicalPairedSolve_equations hν hr j light[j,L[j]] heavy[j,A] heavy[j,D] heavy[j,C]
      heavy[j,L[j]] σ[j] (inv₀ j) (inv₁ j) (f₁.val j)).1
    have he := DFunLike.congr_fun (hInv₀ j) (g₀ j)
    exact he.symm.trans (h.trans (congrArg (fun w : F[j,false] => R₀[j,w]) (hRestrict j)))
  have hEq₁ (j : ℤ) : E₁[j] (g₁ j) = R₁[j,f₁.val j,g₀ j] := by
    have h := (cirPhysicalPairedSolve_equations hν hr j light[j,L[j]] heavy[j,A] heavy[j,D] heavy[j,C]
      heavy[j,L[j]] σ[j] (inv₀ j) (inv₁ j) (f₁.val j)).2
    exact (DFunLike.congr_fun (hInv₁ j) (g₁ j)).symm.trans h
  have hCenter₀ (j k : ℤ) : cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j) = g₀ k := by
    have hF := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr false f₀ j k
    have hInj : Function.Injective E₀[k] := Eq.mp (congrArg (fun E : G[k,false] →L[ℝ] Y[k,false] => Function.Injective E)
      (hInv₀ k)) (inv₀ k).injective
    exact cirCompensatedGaussianLightSolve_changeCenter ha hb hν hr hT ξ j k (f₀.val j) (f₀.val k)
      (g₀ j) (g₀ k) (hF.mono fun _ e => e.1) (hF.mono fun _ e => e.2) hInj (hEq₀ j) (hEq₀ k)
  have hCenter₁ (j k : ℤ) : cirZeroTraceTimeGraph_changeCenter hν hr j k true (g₁ j) = g₁ k := by
    have hF := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr true f₁ j k
    have hInj : Function.Injective E₁[k] := Eq.mp (congrArg (fun E : G[k,true] →L[ℝ] Y[k,true] => Function.Injective E)
      (hInv₁ k)) (inv₁ k).injective
    exact cirCompensatedGaussianRankedHeavySolve_changeCenter ha hb hν hr hT ξ j k (f₁.val j) (f₁.val k)
      (g₀ j) (g₀ k) (g₁ j) (g₁ k) (hCenter₀ j k) (hF.mono fun _ e => e.1) (hF.mono fun _ e => e.2)
      hInj (hEq₁ j) (hEq₁ k)
  exact ⟨g₀,g₁,hEq₀,hEq₁,hCenter₀,hCenter₁,fun _ => rfl⟩

end DufetelleMath.MathematicalFinance
