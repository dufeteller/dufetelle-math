/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetData

/-! The singular and direct Hardy coordinates carry all price derivatives of the affine transport at the same gamma threshold. -/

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

theorem cirMovingHardy_jets (n : ℕ) (k : Bool) :
    HasTimeOperatorJets τ n (fun i _ _ => M[i,k]) :=
  hasTimeOperatorJets_static τ n (fun i => M[i,k])
    (show 0 ≤ C[k] from Real.sqrt_nonneg _)
    (fun i => norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j i:ℝ) b k)

theorem cirMovingAffineDrift_jets (he : ∀ i, Continuous (e i))
    (hf : HasCIRPriceDerivatives n (fun i t x => ν * (d i t).c x))
    (hg : HasCIRPriceDerivatives n (fun i t x => rate/ν * (d i t).D x - rate * (d i t).c x)) :
    HasTimeOperatorJets τ n (fun i h t =>
      cirMovingAffineDrift hν hr (j i:ℝ) b (d₁[i,h,t])) := by
  let P (i : ι) (h t : ℝ) : H[i] →L[ℝ] H[i] :=
    cirMovingPriceMap (μ[i]) (measurable_const.mul (d₁[i,h,t]).smooth_c.continuous.measurable)
      ((d₁[i,h,t]).affine_constant_bound hν)
  let Q (i : ι) (h t : ℝ) : H[i] →L[ℝ] H[i] :=
    cirMovingPriceMap (μ[i])
      ((measurable_const.mul (d₁[i,h,t]).smooth_D.continuous.measurable).sub
        (measurable_const.mul (d₁[i,h,t]).smooth_c.continuous.measurable))
      ((d₁[i,h,t]).affine_linear_bound hν hr)
  obtain ⟨L,hL,hf'⟩ := hf
  obtain ⟨N,hN,hg'⟩ := hg
  have hp := hasTimeOperatorJets_of_translatedPrice (fun i => μ[i]) τ e he
    (fun i t x => ν * (d i t).c x) hL hf' P
    (fun i h t => cirMovingPriceMap_ae (μ[i]) _ ((d₁[i,h,t]).affine_constant_bound hν))
  have hq := hasTimeOperatorJets_of_translatedPrice (fun i => μ[i]) τ e he
    (fun i t x => rate/ν * (d i t).D x - rate * (d i t).c x) hN hg' Q
    (fun i h t => cirMovingPriceMap_ae (μ[i]) _ ((d₁[i,h,t]).affine_linear_bound hν hr))
  exact ((hp.comp (cirMovingHardy_jets hν hr j b τ n true)).add
    (hq.comp (cirMovingHardy_jets hν hr j b τ n false))).smul (Real.sqrt (rate/ν))⁻¹

end DufetelleMath.MathematicalFinance
