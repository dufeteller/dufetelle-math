/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingStateLiftJets
import DufetelleMath.MathematicalFinance.CIRMovingCurrentJets
import DufetelleMath.MathematicalFinance.CIRMovingHorizontalJets
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankLoad

/-! Price jets of the physical rank current and its dual load from the light graph to either pivot. -/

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

local notation "I[" i "," t "]" => cirMovingInverseRankSection hν hr (j i:ℝ) b (α i t) (hb i t)
local notation "L[" i "," t "]" => cirMovingRankSection hν hr (j i:ℝ) b (α i t)
  ((hb i t).trans_lt (by linarith))

variable [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) false)]
local notation "μ₀[" i "]" => cirEnergyMeasure ν rate (j i:ℝ) false
local notation "V₀[" i "]" => (cirClosedEnergyGraph ν rate (μ₀[i]) : Type)
local notation "S₀[" i "]" => cirClosedEnergyGraph_component ν rate (μ₀[i]) 0
local notation "X₀[" i "]" => cirClosedEnergyGraph_component ν rate (μ₀[i]) 1
local notation "Q₀[" i "]" => cirMovingRankObservation hν hr (j i:ℝ) false 0 le_rfl
local notation "Q₁[" i "]" => cirMovingStateMoment hν hr (j i:ℝ) false 0 le_rfl
local notation "RK[" i "," h "," t "]" => cirMovingPhysicalRank hν hr (j i:ℝ) b
  (s₁[i,h,t]) (d₁[i,h,t]) (α i t) (hb i t)

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
include hc ha in
theorem cirMovingPhysicalRank_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasTimeOperatorJets τ n (fun i h t => RK[i,h,t]) := by
  have hx := hasTimeOperatorJets_static τ n (fun i => X₀[i]) zero_le_one
    (fun _ => norm_cirClosedEnergyGraph_component_op_le 1)
  have hs := hasTimeOperatorJets_static τ n (fun i => S₀[i]) zero_le_one
    (fun _ => norm_cirClosedEnergyGraph_component_op_le 0)
  have hq := hasTimeOperatorJets_static τ n (fun i => Q₀[i]) zero_le_one
    (fun i => norm_cirMovingRankObservation_le hν hr (j i:ℝ) false 0 le_rfl)
  have hp := hasTimeOperatorJets_static τ n (fun i => Q₁[i]) (Real.sqrt_nonneg (1+1/ν))
    (fun i => norm_cirMovingStateMoment_le hν hr (j i:ℝ) false 0 le_rfl)
  have hl := cirMovingRankSection_jets hν hr j b τ α hc ha hb n
  have hD := cirMovingStateRankLift_jets hν hr j b τ e d α hc ha hb he hf.inverse hf.direct
  have hA := cirMovingHalfMap_jets (ν := ν) (rate := rate) j b τ e s he hf.half
  exact (hA.comp ((hl.comp hq).comp hx)).add ((hD.comp hp).comp hs)

include hc ha in
theorem cirMovingPhysicalRankLoad_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasTimeOperatorJets τ n (fun i h t => cirMovingPhysicalRankLoad hν hr (j i:ℝ) b
      (s₁[i,h,t]) (d₁[i,h,t]) (α i t) (hb i t)) :=
  (cirMovingHorizontalPair_jets hν hr j b τ e d he hf.score).comp
    (cirMovingPhysicalRank_jets hν hr j b τ e s d α hc ha hb he hf)

end DufetelleMath.MathematicalFinance
