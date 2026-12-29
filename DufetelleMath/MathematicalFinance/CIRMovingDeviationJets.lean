/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetData
import DufetelleMath.MathematicalFinance.CIRMovingShiftDiagonal
import DufetelleMath.MathematicalFinance.CIRInverseTiltStrongContinuity
import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm

/-! The physical projection uses the original gamma law after the inverse tilt. This projection does not vary with price displacement. -/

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

private theorem continuous_nonnegative_comp {Y : Type} [TopologicalSpace Y]
    {f : Ici (0:ℝ) → Y} (hf : Continuous f) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, 0 ≤ g t) : Continuous (fun t => f ⟨g t,h t⟩) :=
  hf.comp (hg.subtype_mk h)

include hc hb in
theorem cirMovingShiftDeviationAt_jets (n : ℕ) :
    HasTimeOperatorJets τ n (fun i _ t => E[i,t]) := by
  have hD : HasTimeOperatorJets τ n (fun i _ t => D[i,t]) := by
    refine hasTimeOperatorJets_continuous τ n (fun i t => D[i,t]) ?_ (abs_nonneg K) ?_
    · intro i u
      have ht := continuous_cirEnergyGraph_inverseTilt_apply hν hr (j i:ℝ) false u
      exact continuous_nonnegative_comp ht (hc i) (ha i)
    · intro i t
      exact (norm_cirEnergyGraph_inverseTilt_uniform_le hν hr (j i:ℝ) false
        (ha i t) (hb i t)).trans (le_abs_self _)
  have hQ := hasTimeOperatorJets_static τ n (fun i => Q[i]) (Real.sqrt_nonneg (1+ν/(ν-1)))
    (fun i => norm_cirClosedConstantMeanLift_light_le hν hr (j i:ℝ))
  exact hD.sub (hQ.comp hD)

end DufetelleMath.MathematicalFinance
