/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingVerticalJets
import DufetelleMath.MathematicalFinance.CIRMovingAffineJets
import DufetelleMath.MathematicalFinance.CIRMovingLocalForm

/-! Price jets of the local horizontal current on each weight, with the original time dependent tilt. -/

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

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
theorem cirMovingHalfMap_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRPriceDerivatives n (fun (_ : ι) t x => (s t).a x/2)) :
    HasTimeOperatorJets τ n (fun i h t => (s₁[i,h,t]).halfMap (μ[i])) := by
  obtain ⟨L,hL,h⟩ := hf
  exact hasTimeOperatorJets_of_translatedPrice (fun i => μ[i]) τ e he
    (fun (_ : ι) t x => (s t).a x/2) hL h _
    (fun i x t => (s₁[i,x,t]).halfMap_ae (μ[i]))

omit [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i:ℝ) b)] in
theorem cirMovingCrossMap_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRPriceDerivatives n (fun (_ : ι) t x => (s t).ρ x * Real.sqrt ((s t).a x) * ξ)) :
    HasTimeOperatorJets τ n (fun i h t => (s₁[i,h,t]).crossMap (μ[i]) ξ) := by
  obtain ⟨L,hL,h⟩ := hf
  exact hasTimeOperatorJets_of_translatedPrice (fun i => μ[i]) τ e he
    (fun (_ : ι) t x => (s t).ρ x * Real.sqrt ((s t).a x) * ξ) hL h _
    (fun i x t => (s₁[i,x,t]).crossMap_ae (μ[i]) ξ)

include hc ha hb in
theorem cirMovingLocalCurrent_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasTimeOperatorJets τ n (fun i h t => cirMovingLocalCurrent hν hr (j i) b
      (s₁[i,h,t]) ξ (d₁[i,h,t]) (α i t)) := by
  have hx := hasTimeOperatorJets_static τ n (fun i => X[i]) zero_le_one
    (fun i => norm_cirClosedEnergyGraph_component_op_le 1)
  have hy := cirMovingVertical_jets hν hr j b τ α hc ha hb n
  have h₁ := cirMovingHalfMap_jets (ν := ν) (rate := rate) j b τ e s he hf.half
  have h₂ := cirMovingCrossMap_jets (ν := ν) (rate := rate) j b τ e s he hf.cross
  have h₃ := cirMovingAffineDrift_jets hν hr j b τ e d he hf.constant hf.linear
  exact ((h₁.comp hx).add (h₂.comp hy)).add h₃

end DufetelleMath.MathematicalFinance
