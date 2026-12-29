/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetData
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRank

/-! The two tilted gamma sections have fixed price order and a common bound across all time graphs. -/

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

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
include hc ha in
theorem cirMovingInverseRankSection_jets (n : ℕ) :
    HasTimeOperatorJets τ n (fun i _ t => I[i,t]) := by
  refine hasTimeOperatorJets_continuous τ n _ ?_ (abs_nonneg (cirMovingRankSectionBound hν hr b true)) ?_
  · intro i u
    exact (continuous_cirMovingInverseRankSection hν hr (j i:ℝ) b (hb i) (hc i)).clm_apply
      (continuous_const (y := u))
  · intro i t
    exact (norm_cirMovingRankSections_le hν hr (j i:ℝ) b (α i t)
      (ha i t) (hb i t)).1.trans (le_abs_self _)

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
include hc ha in
theorem cirMovingRankSection_jets (n : ℕ) :
    HasTimeOperatorJets τ n (fun i _ t => L[i,t]) := by
  refine hasTimeOperatorJets_continuous τ n _ ?_ (abs_nonneg (cirMovingRankSectionBound hν hr b false)) ?_
  · intro i u
    exact (continuous_cirMovingRankSection hν hr (j i:ℝ) b (hb i) (hc i)).clm_apply
      (continuous_const (y := u))
  · intro i t
    exact (norm_cirMovingRankSections_le hν hr (j i:ℝ) b (α i t)
      (ha i t) (hb i t)).2.trans (le_abs_self _)

end DufetelleMath.MathematicalFinance
