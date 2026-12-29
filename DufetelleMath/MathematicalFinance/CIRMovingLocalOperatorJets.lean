/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHorizontalJets
import DufetelleMath.MathematicalFinance.CIRMovingCurrentJets
import DufetelleMath.MathematicalFinance.CIRMovingShiftDiagonal

/-! The reverse vertical contribution and compensating potential cancel in each difference of translated local forms. -/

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

variable (l : ℝ)
local notation "Loc[" i "," h "," t "]" => cirMovingShiftLocalAt hν hr (j i) b
  (s₁[i,h,t]) ξ (d₁[i,h,t]) (α i t) l
local notation "P[" i "," h "," t "]" => cirMovingHorizontalPair hν hr j b e d i h t
local notation "F[" i "," h "," t "]" => cirMovingLocalCurrent hν hr (j i) b
  (s₁[i,h,t]) ξ (d₁[i,h,t]) (α i t)

omit [MetricSpace Θ] in
theorem cirMovingShiftLocalAt_sub (i : ι) (h t : ℝ) (u : V[i]) :
    Loc[i,h,t] u - Loc[i,0,t] u =
      P[i,h,t] (F[i,h,t] u) - P[i,0,t] (F[i,0,t] u) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [cirMovingShiftLocalAt,sub_apply,add_apply,
    cirMovingLocalForm_apply,cirMovingHorizontalPair_apply]
  abel

include hc ha hb in
theorem cirMovingShiftLocalAt_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasTimeOperatorJets τ n (fun i h t => Loc[i,h,t] - Loc[i,0,t]) := by
  have hp := cirMovingHorizontalPair_jets hν hr j b τ e d he hf.score
  have hq := cirMovingLocalCurrent_jets hν hr j b τ e s d α hc ha hb he hf
  exact (hp.comp hq).difference (B := fun i h t => Loc[i,h,t])
    (cirMovingShiftLocalAt_sub (ξ := ξ) hν hr j b e s d α l)

end DufetelleMath.MathematicalFinance
