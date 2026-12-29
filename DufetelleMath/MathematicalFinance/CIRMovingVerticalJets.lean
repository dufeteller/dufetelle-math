/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetData

/-! The factor derivative and its reverse test are independent of price displacement and have uniform operator bounds. -/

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

open private testPair testPair_bound continuous_testPair from DufetelleMath.MathematicalFinance.CIRMovingRankLoad

include hr in
omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
private theorem vertical_nonneg : 0 ≤ K := by
  unfold cirMovingVerticalBudget cirHardyMultiplierBudget
  positivity

include hc ha hb in
theorem cirMovingVertical_jets (n : ℕ) :
    HasTimeOperatorJets τ n (fun i _ t => G[i,t]) := by
  refine hasTimeOperatorJets_continuous τ n _ ?_ (vertical_nonneg (ν := ν) hr) ?_
  · intro i u
    exact (continuous_cirMovingClosedVerticalGradient hν hr (j i:ℝ) b (hc i)).clm_apply continuous_const
  · intro i t
    exact norm_cirMovingVertical_le hν hr (j i:ℝ) b (ha i t) (hb i t)

private theorem factorCorrection_bound (i : ι) : ‖R[i]‖ ≤ C[false] := by
  have hm := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j i:ℝ) b false
  exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hm) fun v =>
    (norm_cirMovingFactorCorrection_le hν hr (j i:ℝ) b v).trans ((M[i,false]).le_of_opNorm_le hm v)

noncomputable def cirMovingReversePair (i : ι) (t : ℝ) : H[i] →L[ℝ] V[i] →L[ℝ] ℝ :=
  testPair (Z[i,t] + R[i])

include hc ha hb in
theorem cirMovingReversePair_jets (n : ℕ) :
    HasTimeOperatorJets τ n (fun i _ => cirMovingReversePair hν hr j b α i) := by
  have hK : 0 ≤ K + C[false] := add_nonneg (vertical_nonneg (ν := ν) hr) (Real.sqrt_nonneg _)
  refine hasTimeOperatorJets_continuous τ n _ ?_ hK ?_
  · intro i u
    exact continuous_testPair
      ((continuous_cirMovingClosedVerticalGradient hν hr (j i:ℝ) b (hc i).neg).add
        (continuous_const (y := R[i]))) (continuous_const (y := u))
  · intro i t
    exact testPair_bound ((norm_add_le (Z[i,t]) (R[i])).trans (add_le_add
      (norm_cirMovingReverseVertical_le hν hr (j i) b (α i t) (ha i t) (hb i t))
      (factorCorrection_bound hν hr j b i)))

end DufetelleMath.MathematicalFinance
