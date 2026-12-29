/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScoreEstimates
import DufetelleMath.MathematicalFinance.CIRMovingFluxLoad

/-! Spatial derivative hypotheses on the scalar market coefficients, before any passage to time or graph operators. -/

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

def HasCIRPriceDerivatives (n : ℕ) (f : ι → Θ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, CIRBoundedPriceDerivatives n C (f i)

structure HasCIRMovingCoefficientJets (ξ : ℝ) (n : ℕ) : Prop where
  half : HasCIRPriceDerivatives n (fun (_ : ι) t x => (s t).a x / 2)
  cross : HasCIRPriceDerivatives n (fun (_ : ι) t x => (s t).ρ x * Real.sqrt ((s t).a x) * ξ)
  constant : HasCIRPriceDerivatives n (fun i t x => ν * (d i t).c x)
  linear : HasCIRPriceDerivatives n (fun i t x => rate/ν * (d i t).D x - rate * (d i t).c x)
  inverse : HasCIRPriceDerivatives n (fun i t x => ν/2 * (d i t).c x)
  direct : HasCIRPriceDerivatives n (fun i t x => (d i t).D x - ν/2 * (d i t).c x)
  score : HasCIRPriceDerivatives n (fun i t => (d i t).score)

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
theorem cirMovingScore_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRPriceDerivatives n (fun i t => (d i t).score)) :
    HasTimeOperatorJets τ n (fun i h t => W[i,h,t]) := by
  obtain ⟨C,hc,h⟩ := hf
  exact hasTimeOperatorJets_of_correctedScore (fun i => μ[i]) τ e he
    (fun i => (j i:ℝ)) (fun i t => (d i t).score) hc h _
    (fun i x t => cirMovingPriceMap_ae (μ[i]) (d₁[i,x,t]).measurable_score (d₁[i,x,t]).bound_score)

end DufetelleMath.MathematicalFinance
