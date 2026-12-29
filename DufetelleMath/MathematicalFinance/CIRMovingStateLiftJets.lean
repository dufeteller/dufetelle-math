/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLiftJets

/-! The rank one state lift is differentiable in price as a sum of the inverse and direct gamma sections with translated multipliers. -/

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
theorem cirMovingStateRankLift_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRPriceDerivatives n (fun i t x => ν/2 * (d i t).c x))
    (hg : HasCIRPriceDerivatives n (fun i t x => (d i t).D x - ν/2 * (d i t).c x)) :
    HasTimeOperatorJets τ n (fun i h t =>
      cirMovingStateRankLift hν hr (j i:ℝ) b (d₁[i,h,t]) (α i t) (hb i t)) := by
  let P (i : ι) (h t : ℝ) : H[i] →L[ℝ] H[i] :=
    cirMovingPriceMap (μ[i]) (measurable_const.mul (d₁[i,h,t]).smooth_c.continuous.measurable)
      ((d₁[i,h,t]).rank_inverse_bound hν)
  let Q (i : ι) (h t : ℝ) : H[i] →L[ℝ] H[i] :=
    cirMovingPriceMap (μ[i]) ((d₁[i,h,t]).smooth_D.continuous.measurable.sub
      (measurable_const.mul (d₁[i,h,t]).smooth_c.continuous.measurable))
      ((d₁[i,h,t]).rank_direct_bound hν)
  obtain ⟨L,hL,hf'⟩ := hf
  obtain ⟨N,hN,hg'⟩ := hg
  have hp := hasTimeOperatorJets_of_translatedPrice (fun i => μ[i]) τ e he
    (fun i t x => ν/2 * (d i t).c x) hL hf' P
    (fun i h t => cirMovingPriceMap_ae (μ[i]) _ ((d₁[i,h,t]).rank_inverse_bound hν))
  have hq := hasTimeOperatorJets_of_translatedPrice (fun i => μ[i]) τ e he
    (fun i t x => (d i t).D x - ν/2 * (d i t).c x) hN hg' Q
    (fun i h t => cirMovingPriceMap_ae (μ[i]) _ ((d₁[i,h,t]).rank_direct_bound hν))
  exact (hp.comp (cirMovingInverseRankSection_jets hν hr j b τ α hc ha hb n)).add
    (hq.comp (cirMovingRankSection_jets hν hr j b τ α hc ha hb n))

end DufetelleMath.MathematicalFinance
