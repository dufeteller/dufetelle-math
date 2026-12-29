/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankJets
import DufetelleMath.MathematicalFinance.CIRMovingDeviationJets
import DufetelleMath.MathematicalFinance.CIRMovingLocalOperatorJets
import DufetelleMath.MathematicalFinance.CIRMovingShiftFeedback

/-! Combine the physical rank load with the inverse tilt and mean subtraction. This gives both the heavy feedback and the variation of the light diagonal. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false

variable {ι Θ : Type*} [MetricSpace Θ] {ν rate a₀ a₁ r B ξ : ℝ} {n : ℕ}
  (hν : 1 < ν) (hr : 0 < rate) (j : ι → ℤ) (b : Bool)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)]
  (τ : ι → Measure ℝ) (e : ι → ℝ → Θ)
  (s : Θ → CIRMovingSurfaceAt a₀ a₁ r) (d : ι → Θ → CIRMovingDriftAt B)
local notation "μ[" i "]" => cirEnergyMeasure ν rate (j i:ℝ) b
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate (μ[i]) : Type)
local notation "H[" i "]" => (Lp ℝ 2 (μ[i]) : Type)
local notation "X[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 1
local notation "M[" i "," k "]" => cirClosedEnergyGraph_hardyMul hν hr (j i:ℝ) b k
local notation "C[" k "]" => cirHardyMultiplierBudget ν rate k
local notation "d₁[" i "," h "," t "]" => (d i (e i t)).priceShift (j i:ℝ) h
local notation "s₁[" i "," h "," t "]" => (s (e i t)).priceShift h
local notation "U[" i "," h "," t "]" => cirMovingPriceCorrection hν hr (j i:ℝ) b (d₁[i,h,t])
local notation "W[" i "," h "," t "]" => cirMovingPriceMap (μ[i])
  (d₁[i,h,t]).measurable_score (d₁[i,h,t]).bound_score

variable (α : ι → ℝ → ℝ) (hc : ∀ i, Continuous (α i))
  (ha : ∀ i t, 0 ≤ α i t) (hb : ∀ i t, α i t ≤ rate / 4)

local notation "G[" i "," t "]" => cirMovingClosedVerticalGradient hν hr (j i:ℝ) b (α i t)
local notation "Z[" i "," t "]" => cirMovingClosedVerticalGradient hν hr (j i:ℝ) b (-(α i t))
local notation "R[" i "]" => cirMovingFactorCorrection hν hr (j i:ℝ) b
local notation "K" => cirMovingVerticalBudget ν rate

variable [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) false)]
local notation "E[" i "," t "]" => cirMovingShiftDeviationAt hν hr (j i) (α i t) (ha i t)
local notation "D[" i "," t "]" => cirEnergyGraph_inverseTilt hν hr (j i:ℝ) false (α i t) (ha i t)
local notation "Q[" i "]" => cirClosedConstantMeanLift hν hr (j i:ℝ) false

variable (l : ℝ)

local notation "RK[" i "," h "," t "]" => cirMovingShiftRankAt hν hr (j i) b
  (s₁[i,h,t]) (d₁[i,h,t]) (α i t) (ha i t) (hb i t)
local notation "Loc₀[" i "," h "," t "]" => cirMovingShiftLocalAt hν hr (j i) false
  (s₁[i,h,t]) ξ (d₁[i,h,t]) (α i t) l
local notation "Diag[" i "," h "," t "]" => cirMovingShiftLightAt hν hr (j i)
  (s₁[i,h,t]) ξ (d₁[i,h,t]) (α i t) l (ha i t) (hb i t)

include hc in
theorem cirMovingShiftRankAt_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasTimeOperatorJets τ n (fun i h t => RK[i,h,t]) :=
  (cirMovingPhysicalRankLoad_jets hν hr j b τ e s d α hc ha hb he hf).comp
    (cirMovingShiftDeviationAt_jets hν hr j τ α hc ha hb n)

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
include hc in
theorem cirMovingShiftLightAt_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasTimeOperatorJets τ n (fun i h t => Diag[i,h,t] - Diag[i,0,t]) := by
  have ha' := cirMovingShiftLocalAt_jets hν hr j false τ e s d α hc ha hb l he hf
  have hb' := cirMovingShiftRankAt_jets hν hr j false τ e s d α hc ha hb he hf
  refine (ha'.sub (hb'.sub hb'.freeze)).congr ?_
  intro i h t u
  simp only [cirMovingShiftLightAt,sub_apply]
  abel

end DufetelleMath.MathematicalFinance
