/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetData

/-! Put the score on the current using symmetry of the real multiplier, keeping the final dual pairings fixed. -/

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

open private testPair testPair_bound from DufetelleMath.MathematicalFinance.CIRMovingRankLoad

theorem cirMovingPriceMap_symmetric (m : Measure (ℝ × ℝ)) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (u v : Lp ℝ 2 m) :
    inner ℝ u (cirMovingPriceMap m hf hb v) = inner ℝ (cirMovingPriceMap m hf hb u) v := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cirMovingPriceMap_ae m hf hb v,cirMovingPriceMap_ae m hf hb u] with z hv hu
  rw [hv,hu,Real.inner_apply,Real.inner_apply]
  ring

noncomputable def cirMovingHorizontalPair (i : ι) (h t : ℝ) :
    H[i] →L[ℝ] V[i] →L[ℝ] ℝ := testPair (X[i]+U[i,h,t])

omit [MetricSpace Θ] in
theorem cirMovingHorizontalPair_apply (i : ι) (h t : ℝ) (u : H[i]) (v : V[i]) :
    cirMovingHorizontalPair hν hr j b e d i h t u v = inner ℝ u (X[i] v + U[i,h,t] v) := rfl

theorem cirMovingHorizontalPair_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRPriceDerivatives n (fun i t => (d i t).score)) :
    HasTimeOperatorJets τ n (cirMovingHorizontalPair hν hr j b e d) := by
  have hx := hasTimeOperatorJets_static τ n (fun i => testPair (X[i])) zero_le_one
    (fun i => testPair_bound (norm_cirClosedEnergyGraph_component_op_le 1))
  have hm := hasTimeOperatorJets_static τ n (fun i => testPair (M[i,false]))
    (show 0 ≤ C[false] from Real.sqrt_nonneg _)
    (fun i => testPair_bound (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j i:ℝ) b false))
  have hw := cirMovingScore_jets (ν := ν) (rate := rate) j b τ e d he hf
  refine (hx.add ((hm.comp hw).smul (Real.sqrt (rate/ν)))).congr ?_
  intro i h t u
  apply ContinuousLinearMap.ext
  intro v
  change inner ℝ u (X[i] v) + Real.sqrt (rate/ν) * inner ℝ (W[i,h,t] u) (M[i,false] v) =
    inner ℝ u (X[i] v + Real.sqrt (rate/ν) • W[i,h,t] (M[i,false] v))
  rw [inner_add_right,real_inner_smul_right,cirMovingPriceMap_symmetric]

end DufetelleMath.MathematicalFinance
